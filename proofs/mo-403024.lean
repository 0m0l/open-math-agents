import OMAStatements.S_mo_403024

/-!
Proof of all five parts. The internal truth predicates are built from satisfaction tables.
A table is a set of entries `(code, A, S)` where `A` is a set of internal environments and
`S ⊆ A` consists of those satisfying the coded bounded formula, subject to Tarski clauses that
refer only to entries of the same table. Any valid table is correct on genuine codes, by
induction on the formula, and a valid table with a prescribed entry exists, built with pairing,
union, bounded separation and collection. Unbounded quantifier blocks of a code are handled by
chains of environment extensions indexed by finite ordinals. This gives a fixed formula at each
level of the hierarchy, which is complete for the level by the obvious reduction. The strictness
statements follow by diagonalisation with one self-referential substitution, and the remaining
parts by composing reductions.
-/

namespace OMA.mo_403024_proof

open OMA.S_mo_403024

open Classical

theorem cz {M : Type} (x : M) (env : Nat → M) : consEnv x env 0 = x := rfl
theorem cs {M : Type} (x : M) (env : Nat → M) (k : Nat) : consEnv x env (k + 1) = env k := rfl

/-! ## Renaming of variables -/

def lift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ρ k + 1

def ren (ρ : Nat → Nat) : Delta0Form → Delta0Form
  | .mem i j => .mem (ρ i) (ρ j)
  | .eq i j => .eq (ρ i) (ρ j)
  | .bot => .bot
  | .imp φ ψ => .imp (ren ρ φ) (ren ρ ψ)
  | .bex b φ => .bex (ρ b) (ren (lift ρ) φ)

theorem cons_lift {M : Type} (x : M) (env : Nat → M) (ρ : Nat → Nat) :
    (fun k => consEnv x env (lift ρ k)) = consEnv x (fun k => env (ρ k)) := by
  funext k; cases k <;> rfl

theorem ev_ren {M : Type} (mem : M → M → Prop) (φ : Delta0Form) :
    ∀ (ρ : Nat → Nat) (env : Nat → M),
      evalDelta0 mem env (ren ρ φ) ↔ evalDelta0 mem (fun k => env (ρ k)) φ := by
  induction φ with
  | mem i j => intro ρ env; exact Iff.rfl
  | eq i j => intro ρ env; exact Iff.rfl
  | bot => intro ρ env; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro ρ env
    show (evalDelta0 mem env (ren ρ φ) → evalDelta0 mem env (ren ρ ψ)) ↔ _
    rw [ih1, ih2]; exact Iff.rfl
  | bex b φ ih =>
    intro ρ env
    show (∃ x, mem x (env (ρ b)) ∧ evalDelta0 mem (consEnv x env) (ren (lift ρ) φ)) ↔
      ∃ x, mem x (env (ρ b)) ∧ evalDelta0 mem (consEnv x (fun k => env (ρ k))) φ
    simp only [ih, cons_lift]

/-! ## Propositional and bounded abbreviations -/

def neg (φ : Delta0Form) : Delta0Form := .imp φ .bot
def conj (φ ψ : Delta0Form) : Delta0Form := neg (.imp φ (neg ψ))
def disj (φ ψ : Delta0Form) : Delta0Form := .imp (neg φ) ψ
def biff (φ ψ : Delta0Form) : Delta0Form := conj (.imp φ ψ) (.imp ψ φ)
def ball (b : Nat) (φ : Delta0Form) : Delta0Form := neg (.bex b (neg φ))

section
variable {M : Type} (mem : M → M → Prop) (env : Nat → M)

theorem ev_imp (φ ψ : Delta0Form) : evalDelta0 mem env (.imp φ ψ) ↔
    (evalDelta0 mem env φ → evalDelta0 mem env ψ) := Iff.rfl
theorem ev_mem (i j : Nat) : evalDelta0 mem env (.mem i j) ↔ mem (env i) (env j) := Iff.rfl
theorem ev_eq (i j : Nat) : evalDelta0 mem env (.eq i j) ↔ env i = env j := Iff.rfl
theorem ev_bot : evalDelta0 mem env .bot ↔ False := Iff.rfl
theorem ev_bex (b : Nat) (φ : Delta0Form) : evalDelta0 mem env (.bex b φ) ↔
    ∃ x, mem x (env b) ∧ evalDelta0 mem (consEnv x env) φ := Iff.rfl
theorem ev_neg (φ : Delta0Form) : evalDelta0 mem env (neg φ) ↔ ¬ evalDelta0 mem env φ := Iff.rfl
theorem ev_conj (φ ψ : Delta0Form) : evalDelta0 mem env (conj φ ψ) ↔
    evalDelta0 mem env φ ∧ evalDelta0 mem env ψ := by
  show ¬ (_ → ¬ _) ↔ _
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun h1 => h fun h2 => absurd h2 h1,
      Classical.byContradiction fun h1 => h fun _ => h1⟩
  · intro h h'; exact h' h.1 h.2
theorem ev_disj (φ ψ : Delta0Form) : evalDelta0 mem env (disj φ ψ) ↔
    evalDelta0 mem env φ ∨ evalDelta0 mem env ψ := by
  show (¬ _ → _) ↔ _
  constructor
  · intro h
    by_cases h1 : evalDelta0 mem env φ
    · exact Or.inl h1
    · exact Or.inr (h h1)
  · intro h h1
    cases h with
    | inl h => exact absurd h h1
    | inr h => exact h
theorem ev_biff (φ ψ : Delta0Form) : evalDelta0 mem env (biff φ ψ) ↔
    (evalDelta0 mem env φ ↔ evalDelta0 mem env ψ) := by
  rw [biff, ev_conj, ev_imp, ev_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem ev_ball (b : Nat) (φ : Delta0Form) : evalDelta0 mem env (ball b φ) ↔
    ∀ x, mem x (env b) → evalDelta0 mem (consEnv x env) φ := by
  show ¬ (∃ x, mem x (env b) ∧ ¬ _) ↔ _
  constructor
  · intro h x hx
    exact Classical.byContradiction fun h1 => h ⟨x, hx, h1⟩
  · intro h ⟨x, hx, h1⟩
    exact h1 (h x hx)
end

theorem ev_sh {M : Type} (mem : M → M → Prop) (φ : Delta0Form) (x : M) (env : Nat → M) :
    evalDelta0 mem (consEnv x env) (ren Nat.succ φ) ↔ evalDelta0 mem env φ := by
  rw [ev_ren]; exact Iff.rfl

/-! ## Set theory in a model -/

section
variable (M : ZFModel)

theorem mem_pair {z x y : M.Carrier} : M.mem z (M.pair x y) ↔ z = x ∨ z = y := M.pair_spec z x y

theorem pair_eq {a b c d : M.Carrier} (h : M.pair a b = M.pair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := (mem_pair M).mp (h ▸ (mem_pair M).mpr (Or.inl rfl))
  have hb : b = c ∨ b = d := (mem_pair M).mp (h ▸ (mem_pair M).mpr (Or.inr rfl))
  have hc : c = a ∨ c = b := (mem_pair M).mp (h.symm ▸ (mem_pair M).mpr (Or.inl rfl))
  have hd : d = a ∨ d = b := (mem_pair M).mp (h.symm ▸ (mem_pair M).mpr (Or.inr rfl))
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · subst ha; subst hb
    rcases hd with hd | hd
    · exact Or.inl ⟨rfl, hd.symm⟩
    · exact Or.inl ⟨rfl, hd.symm⟩
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · subst ha; subst hb
    rcases hc with hc | hc
    · exact Or.inl ⟨hc.symm, rfl⟩
    · exact Or.inl ⟨hc.symm, rfl⟩

theorem op_inj {a b c d : M.Carrier} (h : op M a b = op M c d) : a = c ∧ b = d := by
  rcases pair_eq M h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hac : a = c := by rcases pair_eq M h1 with ⟨e, _⟩ | ⟨e, _⟩ <;> exact e
    subst hac
    rcases pair_eq M h2 with ⟨_, e⟩ | ⟨e1, e2⟩
    · exact ⟨rfl, e⟩
    · exact ⟨rfl, e2.trans e1⟩
  · have h3 : a = c ∧ a = d := by
      rcases pair_eq M h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1, e2⟩
      · exact ⟨e2, e1⟩
    have h4 : a = c ∧ b = c := by
      rcases pair_eq M h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact ⟨e1, e2⟩
    exact ⟨h3.1, h4.2.trans (h3.1.symm.trans h3.2)⟩

theorem mem_union {z x : M.Carrier} : M.mem z (M.union x) ↔ ∃ y, M.mem y x ∧ M.mem z y :=
  M.union_spec z x

theorem mem_vSucc {z x : M.Carrier} : M.mem z (vSucc M x) ↔ M.mem z x ∨ z = x := by
  show M.mem z (M.union (M.pair x (M.pair x x))) ↔ _
  rw [mem_union]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases (mem_pair M).mp hy with rfl | rfl
    · exact Or.inl hz
    · rcases (mem_pair M).mp hz with h | h <;> exact Or.inr h
  · rintro (h | h)
    · exact ⟨x, (mem_pair M).mpr (Or.inl rfl), h⟩
    · exact ⟨M.pair x x, (mem_pair M).mpr (Or.inr rfl), (mem_pair M).mpr (Or.inl h)⟩

theorem mem_natCode {t : M.Carrier} : ∀ {k : Nat}, M.mem t (natCode M k) ↔ ∃ i, i < k ∧ t = natCode M i
  | 0 => by
    show M.mem t M.empty ↔ _
    exact ⟨fun h => absurd h (M.empty_spec t), fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1 => by
    show M.mem t (vSucc M (natCode M k)) ↔ _
    rw [mem_vSucc, mem_natCode]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (by rw [h])

theorem natCode_irrefl : ∀ k : Nat, ¬ M.mem (natCode M k) (natCode M k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    obtain ⟨i, hi, e⟩ := (mem_natCode M).mp h
    have h2 := h
    rw [e] at h2
    exact ih i hi (by rw [e] at h; rw [← e]; exact (e ▸ h2))

theorem natCode_inj {i j : Nat} (h : natCode M i = natCode M j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have h1 : M.mem (natCode M i) (natCode M j) := (mem_natCode M).mpr ⟨i, hij, rfl⟩
    rw [← h] at h1
    exact absurd h1 (natCode_irrefl M i)
  · exact hij
  · have h1 : M.mem (natCode M j) (natCode M i) := (mem_natCode M).mpr ⟨j, hij, rfl⟩
    rw [h] at h1
    exact absurd h1 (natCode_irrefl M j)

theorem natCode_succ (k : Nat) : natCode M (k + 1) = vSucc M (natCode M k) := rfl

theorem natCode_ne_empty (k : Nat) : natCode M (k + 1) ≠ M.empty := by
  intro h
  have h1 : M.mem (natCode M k) (natCode M (k + 1)) := (mem_natCode M).mpr ⟨k, Nat.lt_succ_self k, rfl⟩
  rw [h] at h1
  exact M.empty_spec _ h1

theorem empty_eq_natCode : M.empty = natCode M 0 := rfl

theorem pred_natCode {k : Nat} {j0 : M.Carrier} (h1 : M.mem j0 (natCode M (k + 1)))
    (h2 : natCode M (k + 1) = vSucc M j0) : j0 = natCode M k := by
  obtain ⟨i, _, rfl⟩ := (mem_natCode M).mp h1
  have : i + 1 = k + 1 := natCode_inj M (by rw [natCode_succ]; exact h2.symm)
  rw [show i = k by omega]

theorem ext_iff {x y : M.Carrier} : x = y ↔ ∀ z, M.mem z x ↔ M.mem z y :=
  ⟨fun h z => h ▸ Iff.rfl, M.ext x y⟩

end

end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable (M : ZFModel)


def fEmpty (u : Nat) : Delta0Form := ball u .bot
def fPair (u a b : Nat) : Delta0Form :=
  conj (ball u (disj (.eq 0 (a + 1)) (.eq 0 (b + 1)))) (conj (.mem a u) (.mem b u))
def fOp (u a b : Nat) : Delta0Form :=
  .bex u (.bex (u + 1) (conj (fPair 1 (a + 2) (a + 2)) (conj (fPair 0 (a + 2) (b + 2)) (fPair (u + 2) 1 0))))
def rOp : Nat → Nat
  | 0 => 0
  | 1 => 2
  | k + 2 => k + 4
def exOp (u : Nat) (body : Delta0Form) : Delta0Form :=
  .bex u (.bex 0 (.bex (u + 2) (.bex 0 (conj (fOp (u + 4) 2 0) (ren rOp body)))))
def allOp (u : Nat) (body : Delta0Form) : Delta0Form := neg (exOp u (neg body))
def fSucc (u a : Nat) : Delta0Form :=
  conj (ball u (disj (.mem 0 (a + 1)) (.eq 0 (a + 1)))) (conj (.mem a u) (ball a (.mem 0 (u + 1))))
def fNat : Nat → Nat → Delta0Form
  | 0, u => fEmpty u
  | k + 1, u => .bex u (conj (fNat k 0) (fSucc (u + 1) 0))

variable {M}

theorem ev_fEmpty (env : Nat → M.Carrier) (u : Nat) : evalDelta0 M.mem env (fEmpty u) ↔ env u = M.empty := by
  rw [fEmpty, ev_ball, ext_iff]
  constructor
  · intro h z; exact ⟨fun hz => (h z hz).elim, fun hz => absurd hz (M.empty_spec z)⟩
  · intro h z hz; exact M.empty_spec z ((h z).mp hz)

theorem ev_fPair (env : Nat → M.Carrier) (u a b : Nat) :
    evalDelta0 M.mem env (fPair u a b) ↔ env u = M.pair (env a) (env b) := by
  simp only [fPair, ev_conj, ev_ball, ev_disj, ev_eq, ev_mem, cz, cs]
  rw [ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ z
    rw [mem_pair]
    constructor
    · exact h1 z
    · rintro (rfl | rfl)
      · exact h2
      · exact h3
  · intro h
    refine ⟨fun z hz => (mem_pair M).mp ((h z).mp hz), (h _).mpr ((mem_pair M).mpr (Or.inl rfl)),
      (h _).mpr ((mem_pair M).mpr (Or.inr rfl))⟩

theorem ev_fOp (env : Nat → M.Carrier) (u a b : Nat) :
    evalDelta0 M.mem env (fOp u a b) ↔ env u = op M (env a) (env b) := by
  simp only [fOp, ev_bex, ev_conj, ev_fPair, cz, cs]
  constructor
  · rintro ⟨s, -, t, -, hs, ht, hu⟩
    rw [hu, hs, ht]; rfl
  · intro h
    refine ⟨M.pair (env a) (env a), ?_, M.pair (env a) (env b), ?_, rfl, rfl, ?_⟩
    · rw [h]; exact (mem_pair M).mpr (Or.inl rfl)
    · rw [h]; exact (mem_pair M).mpr (Or.inr rfl)
    · exact h

theorem ev_exOp (env : Nat → M.Carrier) (u : Nat) (body : Delta0Form) :
    evalDelta0 M.mem env (exOp u body) ↔ ∃ a b, env u = op M a b ∧ evalDelta0 M.mem (consEnv b (consEnv a env)) body := by
  simp only [exOp, ev_bex, ev_conj, ev_fOp, ev_ren, cz, cs]
  have e : ∀ (a b x y : M.Carrier), (fun k => consEnv b (consEnv x (consEnv a (consEnv y env))) (rOp k))
      = consEnv b (consEnv a env) := by
    intro a b x y; funext k
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => rfl
  constructor
  · rintro ⟨s, -, a, -, t, -, b, -, hu, hb⟩
    exact ⟨a, b, hu, by rw [e] at hb; exact hb⟩
  · rintro ⟨a, b, hu, hb⟩
    refine ⟨M.pair a a, ?_, a, (mem_pair M).mpr (Or.inl rfl), M.pair a b, ?_, b,
      (mem_pair M).mpr (Or.inr rfl), hu, by rw [e]; exact hb⟩
    · rw [hu]; exact (mem_pair M).mpr (Or.inl rfl)
    · rw [hu]; exact (mem_pair M).mpr (Or.inr rfl)

theorem ev_allOp (env : Nat → M.Carrier) (u : Nat) (body : Delta0Form) :
    evalDelta0 M.mem env (allOp u body) ↔ ∀ a b, env u = op M a b → evalDelta0 M.mem (consEnv b (consEnv a env)) body := by
  rw [allOp, ev_neg, ev_exOp]
  constructor
  · intro h a b hu
    exact Classical.byContradiction fun h1 => h ⟨a, b, hu, h1⟩
  · rintro h ⟨a, b, hu, h1⟩
    exact h1 (h a b hu)

theorem ev_fSucc (env : Nat → M.Carrier) (u a : Nat) :
    evalDelta0 M.mem env (fSucc u a) ↔ env u = vSucc M (env a) := by
  simp only [fSucc, ev_conj, ev_ball, ev_disj, ev_eq, ev_mem, cz, cs]
  rw [ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ z
    rw [mem_vSucc]
    constructor
    · exact h1 z
    · rintro (h | rfl)
      · exact h3 z h
      · exact h2
  · intro h
    refine ⟨fun z hz => (mem_vSucc M).mp ((h z).mp hz), (h _).mpr ((mem_vSucc M).mpr (Or.inr rfl)),
      fun z hz => (h z).mpr ((mem_vSucc M).mpr (Or.inl hz))⟩

theorem ev_fNat (k : Nat) : ∀ (env : Nat → M.Carrier) (u : Nat),
    evalDelta0 M.mem env (fNat k u) ↔ env u = natCode M k := by
  induction k with
  | zero => intro env u; exact ev_fEmpty env u
  | succ k ih =>
    intro env u
    simp only [fNat, ev_bex, ev_conj, ih, ev_fSucc, cz, cs]
    constructor
    · rintro ⟨x, -, rfl, h⟩; exact h
    · intro h
      exact ⟨natCode M k, by rw [h]; exact (mem_natCode M).mpr ⟨k, Nat.lt_succ_self k, rfl⟩, rfl, h⟩

/-! ### Environments -/

/-- Lookup with default. -/
def LookV (fin p i : M.Carrier) (B : M.Carrier → Prop) : Prop :=
  (∃ v, M.mem (op M i v) fin ∧ B v) ∨ ((¬ ∃ v, M.mem (op M i v) fin) ∧ B p)

def r1 : Nat → Nat
  | 0 => 0
  | k + 1 => k + 3
def r2 (p : Nat) : Nat → Nat
  | 0 => p
  | k + 1 => k

def fLook (fin p i : Nat) (body : Delta0Form) : Delta0Form :=
  disj (.bex fin (exOp 0 (conj (.eq 1 (i + 3)) (ren r1 body))))
    (conj (neg (.bex fin (exOp 0 (.eq 1 (i + 3))))) (ren (r2 p) body))

theorem ev_fLook (env : Nat → M.Carrier) (fin p i : Nat) (body : Delta0Form) :
    evalDelta0 M.mem env (fLook fin p i body) ↔
      LookV (env fin) (env p) (env i) (fun u => evalDelta0 M.mem (consEnv u env) body) := by
  simp only [fLook, ev_disj, ev_conj, ev_neg, ev_bex, ev_exOp, ev_eq, ev_ren, cz, cs]
  have e1 : ∀ (q a b : M.Carrier), (fun k => consEnv b (consEnv a (consEnv q env)) (r1 k)) =
      consEnv b env := by
    intro q a b; funext k; cases k <;> rfl
  have e2 : (fun k => env (r2 p k)) = consEnv (env p) env := by
    funext k; cases k <;> rfl
  simp only [e1, e2, LookV]
  constructor
  · rintro (⟨q, hq, a, b, rfl, rfl, h⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨b, hq, h⟩
    · refine Or.inr ⟨?_, h2⟩
      rintro ⟨v, hv⟩
      exact h1 ⟨_, hv, env i, v, rfl, rfl⟩
  · rintro (⟨v, hv, h⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨_, hv, env i, v, rfl, rfl, h⟩
    · refine Or.inr ⟨?_, h2⟩
      rintro ⟨q, hq, a, b, rfl, h⟩
      exact h1 ⟨b, h ▸ hq⟩

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable {M : ZFModel}

theorem mem_up {z x y : M.Carrier} : M.mem z (M.union (M.pair x y)) ↔ M.mem z x ∨ M.mem z y := by
  rw [mem_union]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_pair M).mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (h | h)
    · exact ⟨x, (mem_pair M).mpr (Or.inl rfl), h⟩
    · exact ⟨y, (mem_pair M).mpr (Or.inr rfl), h⟩

theorem mem_single {z x : M.Carrier} : M.mem z (M.pair x x) ↔ z = x := by
  rw [mem_pair]; exact ⟨fun h => h.elim id id, Or.inl⟩

/-- An internal environment: a finite part with natural number keys, and a default. -/
def Rep (E : M.Carrier) (e : Nat → M.Carrier) : Prop :=
  ∃ fin p, E = op M fin p ∧ (∀ q, M.mem q fin → ∃ i, q = op M (natCode M i) (e i)) ∧
    ∀ i, (∃ v, M.mem (op M (natCode M i) v) fin) ∨ e i = p

theorem Rep_look {E : M.Carrier} {e : Nat → M.Carrier} (h : Rep E e) {fin p : M.Carrier}
    (hE : E = op M fin p) (i : Nat) (B : M.Carrier → Prop) :
    LookV fin p (natCode M i) B ↔ B (e i) := by
  obtain ⟨fin0, p0, hE0, h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := op_inj M (hE0.symm.trans hE)
  have key : ∀ v, M.mem (op M (natCode M i) v) fin0 → v = e i := by
    intro v hv
    obtain ⟨j, hj⟩ := h1 _ hv
    obtain ⟨h3, h4⟩ := op_inj M hj
    rw [natCode_inj M h3]
    exact h4
  unfold LookV
  constructor
  · rintro (⟨v, hv, hB⟩ | ⟨hn, hB⟩)
    · rw [← key v hv]; exact hB
    · rcases h2 i with ⟨v, hv⟩ | hp
      · exact absurd ⟨v, hv⟩ hn
      · rw [hp]; exact hB
  · intro hB
    by_cases hv : ∃ v, M.mem (op M (natCode M i) v) fin0
    · obtain ⟨v, hv⟩ := hv
      exact Or.inl ⟨v, hv, by rw [key v hv]; exact hB⟩
    · refine Or.inr ⟨hv, ?_⟩
      rcases h2 i with h | hp
      · exact absurd h hv
      · rw [← hp]; exact hB

/-- The environment obtained by putting `y` in front. -/
def ConsM (E' y E : M.Carrier) : Prop :=
  ∃ fin p, E = op M fin p ∧ ∃ fin' p', E' = op M fin' p' ∧ p' = p ∧
    (∃ q', M.mem q' fin' ∧ ∃ e0 y', q' = op M e0 y' ∧ e0 = M.empty ∧ y' = y) ∧
    (∀ q, M.mem q fin → ∀ i v, q = op M i v →
      ∃ q', M.mem q' fin' ∧ ∃ s v', q' = op M s v' ∧ s = vSucc M i ∧ v' = v) ∧
    (∀ q', M.mem q' fin' → (∃ e0 y', q' = op M e0 y' ∧ e0 = M.empty ∧ y' = y) ∨
      (∃ q, M.mem q fin ∧ ∃ i v, q = op M i v ∧ ∃ s v', q' = op M s v' ∧ s = vSucc M i ∧ v' = v))

def fCons (E' y E : Nat) : Delta0Form :=
  exOp E (exOp (E' + 2) (conj (.eq 0 2) (conj
    (.bex 1 (exOp 0 (conj (fEmpty 1) (.eq 0 (y + 7)))))
    (conj (ball 3 (allOp 0 (.bex 4 (exOp 0 (conj (fSucc 1 4) (.eq 0 3))))))
      (ball 1 (disj (exOp 0 (conj (fEmpty 1) (.eq 0 (y + 7))))
        (.bex 4 (exOp 0 (exOp 3 (conj (fSucc 1 3) (.eq 0 2)))))))))))

theorem ev_fCons (env : Nat → M.Carrier) (E' y E : Nat) :
    evalDelta0 M.mem env (fCons E' y E) ↔ ConsM (env E') (env y) (env E) := by
  simp only [fCons, ev_exOp, ev_conj, ev_bex, ev_ball, ev_allOp, ev_disj, ev_eq, ev_fEmpty,
    ev_fSucc, cz, cs]
  rfl

theorem Rep_cons {E E' y : M.Carrier} {e : Nat → M.Carrier} (h : Rep E e) (hc : ConsM E' y E) :
    Rep E' (consEnv y e) := by
  obtain ⟨fin0, p0, hE0, h1, h2⟩ := h
  obtain ⟨fin, p, hE, fin', p', rfl, rfl, hA, hB, hC⟩ := hc
  obtain ⟨rfl, rfl⟩ := op_inj M (hE0.symm.trans hE)
  refine ⟨fin', p0, rfl, ?_, ?_⟩
  · intro q' hq'
    rcases hC q' hq' with ⟨e0, y', rfl, rfl, rfl⟩ | ⟨q, hq, i, v, rfl, s, v', rfl, rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨j, hj⟩ := h1 _ hq
      obtain ⟨rfl, rfl⟩ := op_inj M hj
      exact ⟨j + 1, rfl⟩
  · intro i
    cases i with
    | zero =>
      obtain ⟨q', hq', e0, y', rfl, rfl, rfl⟩ := hA
      exact Or.inl ⟨y', hq'⟩
    | succ j =>
      rcases h2 j with ⟨v, hv⟩ | hp
      · obtain ⟨q', hq', s, v', rfl, rfl, rfl⟩ := hB _ hv _ _ rfl
        exact Or.inl ⟨v', hq'⟩
      · exact Or.inr hp

theorem Cons_unique {E1 E2 y E : M.Carrier} (h1 : ConsM E1 y E) (h2 : ConsM E2 y E) : E1 = E2 := by
  obtain ⟨fin, p, hE, f1, p1, rfl, rfl, hA1, hB1, hC1⟩ := h1
  obtain ⟨fin2, p2, hE2, f2, p3, rfl, rfl, hA2, hB2, hC2⟩ := h2
  obtain ⟨rfl, rfl⟩ := op_inj M (hE.symm.trans hE2)
  have sub : ∀ (fa fb : M.Carrier),
      (∃ q', M.mem q' fb ∧ ∃ e0 y', q' = op M e0 y' ∧ e0 = M.empty ∧ y' = y) →
      (∀ q, M.mem q fin → ∀ i v, q = op M i v →
        ∃ q', M.mem q' fb ∧ ∃ s v', q' = op M s v' ∧ s = vSucc M i ∧ v' = v) →
      (∀ q', M.mem q' fa → (∃ e0 y', q' = op M e0 y' ∧ e0 = M.empty ∧ y' = y) ∨
        (∃ q, M.mem q fin ∧ ∃ i v, q = op M i v ∧ ∃ s v', q' = op M s v' ∧ s = vSucc M i ∧ v' = v)) →
      ∀ z, M.mem z fa → M.mem z fb := by
    intro fa fb hA hB hC z hz
    rcases hC z hz with ⟨e0, y', rfl, rfl, rfl⟩ | ⟨q, hq, i, v, rfl, s, v', rfl, rfl, rfl⟩
    · obtain ⟨q', hq', e0, y'', rfl, rfl, rfl⟩ := hA
      exact hq'
    · obtain ⟨q', hq', s, v'', rfl, rfl, rfl⟩ := hB _ hq _ _ rfl
      exact hq'
  have : f1 = f2 := (ext_iff M).mpr fun z =>
    ⟨sub f1 f2 hA2 hB2 hC1 z, sub f2 f1 hA1 hB1 hC2 z⟩
  rw [this]

theorem Cons_exists {E : M.Carrier} (y : M.Carrier) (hE : ∃ fin p, E = op M fin p) :
    ∃ E', ConsM E' y E := by
  obtain ⟨fin, p, rfl⟩ := hE
  -- collect the shifted entries
  let φ : Delta0Form := allOp 1 (exOp 2 (conj (fSucc 1 3) (.eq 0 2)))
  have hφ : ∀ (env : Nat → M.Carrier) (out x : M.Carrier),
      evalDelta0 M.mem (consEnv out (consEnv x env)) φ ↔
        ∀ i v, x = op M i v → ∃ s v', out = op M s v' ∧ s = vSucc M i ∧ v' = v := by
    intro env out x
    simp only [φ, ev_allOp, ev_exOp, ev_conj, ev_fSucc, ev_eq, cz, cs]
  have htot : ∀ x, M.mem x fin → ∃ out,
      evalSigma M.mem (consEnv out (consEnv x (fun _ => fin))) (SigmaForm.base φ) := by
    intro x _
    show ∃ out, evalDelta0 M.mem _ φ
    by_cases hx : ∃ i v, x = op M i v
    · obtain ⟨i, v, rfl⟩ := hx
      refine ⟨op M (vSucc M i) v, (hφ _ _ _).mpr fun i' v' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := op_inj M h
      exact ⟨_, _, rfl, rfl, rfl⟩
    · refine ⟨x, (hφ _ _ _).mpr fun i v h => absurd ⟨i, v, h⟩ hx⟩
  obtain ⟨B, hB⟩ := M.collection (SigmaForm.base φ) (fun _ => fin) fin htot
  let ψ : Delta0Form := .bex 1 (exOp 0 (exOp 3 (conj (fSucc 1 3) (.eq 0 2))))
  obtain ⟨Sh, hSh⟩ := M.sepDelta0 ψ (fun _ => fin) B
  have hψ : ∀ x, evalDelta0 M.mem (consEnv x (fun _ => fin)) ψ ↔
      ∃ q, M.mem q fin ∧ ∃ i v, q = op M i v ∧ ∃ s v', x = op M s v' ∧ s = vSucc M i ∧ v' = v := by
    intro x
    simp only [ψ, ev_bex, ev_exOp, ev_conj, ev_fSucc, ev_eq, cz, cs]
  let q0 := op M M.empty y
  refine ⟨op M (M.union (M.pair (M.pair q0 q0) Sh)) p, fin, p, rfl, _, p, rfl, rfl,
    ⟨q0, mem_up.mpr (Or.inl (mem_single.mpr rfl)), _, _, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro q hq i v hqe
    obtain ⟨out, hout, hφo⟩ := hB q hq
    obtain ⟨s, v', rfl, hs, hv⟩ := (hφ _ _ _).mp hφo i v hqe
    refine ⟨_, mem_up.mpr (Or.inr ((hSh _).mpr ⟨hout, (hψ _).mpr ⟨q, hq, i, v, hqe, s, v', rfl, hs, hv⟩⟩)),
      s, v', rfl, hs, hv⟩
  · intro q' hq'
    rcases mem_up.mp hq' with h | h
    · exact Or.inl ⟨_, _, mem_single.mp h, rfl, rfl⟩
    · exact Or.inr ((hψ _).mp ((hSh _).mp h).2)

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable {M : ZFModel}

/-! ### Satisfaction tables for bounded formulas -/

def ClauseM (T c A S : M.Carrier) : Prop :=
  (∀ a, M.mem a S → M.mem a A) ∧
  ∀ t r, c = op M t r →
    (t = natCode M 0 → ∀ i j, r = op M i j → ∀ a, M.mem a A →
        (M.mem a S ↔ ∀ fin p, a = op M fin p →
          LookV fin p i (fun u => LookV fin p j (fun w => M.mem u w)))) ∧
    (t = natCode M 1 → ∀ i j, r = op M i j → ∀ a, M.mem a A →
        (M.mem a S ↔ ∀ fin p, a = op M fin p →
          LookV fin p i (fun u => LookV fin p j (fun w => u = w)))) ∧
    (t = natCode M 2 → ∀ a, M.mem a S → False) ∧
    (t = natCode M 3 → ∀ c1 c2, r = op M c1 c2 →
        ∃ q1, M.mem q1 T ∧ ∃ c1' r1, q1 = op M c1' r1 ∧ c1' = c1 ∧ ∃ A1 S1, r1 = op M A1 S1 ∧ A1 = A ∧
        ∃ q2, M.mem q2 T ∧ ∃ c2' r2, q2 = op M c2' r2 ∧ c2' = c2 ∧ ∃ A2 S2, r2 = op M A2 S2 ∧ A2 = A ∧
        ∀ a, M.mem a A → (M.mem a S ↔ (M.mem a S1 → M.mem a S2))) ∧
    (t = natCode M 4 → ∀ b c', r = op M b c' →
        ∃ q', M.mem q' T ∧ ∃ c'' r', q' = op M c'' r' ∧ c'' = c' ∧ ∃ A' S', r' = op M A' S' ∧
        (∀ a, M.mem a A → ∀ fin p, a = op M fin p →
          LookV fin p b (fun u => ∀ y, M.mem y u → ∃ a', M.mem a' A' ∧ ConsM a' y a)) ∧
        ∀ a, M.mem a A → (M.mem a S ↔ ∀ fin p, a = op M fin p →
          LookV fin p b (fun u => ∃ y, M.mem y u ∧ ∃ a', M.mem a' S' ∧ ConsM a' y a)))

def cK0 (A S : Nat) : Delta0Form :=
  .imp (fNat 0 1) (allOp 0 (ball (A + 4) (biff (.mem 0 (S + 5))
      (allOp 0 (fLook 1 0 4 (fLook 2 1 4 (.mem 1 0)))))))
def cK1 (A S : Nat) : Delta0Form :=
  .imp (fNat 1 1) (allOp 0 (ball (A + 4) (biff (.mem 0 (S + 5))
      (allOp 0 (fLook 1 0 4 (fLook 2 1 4 (.eq 1 0)))))))
def cK2 (S : Nat) : Delta0Form := .imp (fNat 2 1) (ball (S + 2) .bot)
def cK3in (A S : Nat) : Delta0Form :=
  exOp 0 (conj (.eq 1 (A + 14)) (ball (A + 14) (biff (.mem 0 (S + 15)) (.imp (.mem 0 6) (.mem 0 1)))))
def cK3 (T A S : Nat) : Delta0Form :=
  .imp (fNat 3 1) (allOp 0 (.bex (T + 4) (exOp 0 (conj (.eq 1 4) (exOp 0 (conj (.eq 1 (A + 9))
      (.bex (T + 9) (exOp 0 (conj (.eq 1 8) (cK3in A S))))))))))
def cK4in (A S : Nat) : Delta0Form :=
  conj (ball (A + 9) (allOp 0 (fLook 1 0 9 (ball 0 (.bex 6 (fCons 0 1 5))))))
      (ball (A + 9) (biff (.mem 0 (S + 10)) (allOp 0 (fLook 1 0 9 (.bex 0 (.bex 5 (fCons 0 1 5)))))))
def cK4 (T A S : Nat) : Delta0Form :=
  .imp (fNat 4 1) (allOp 0 (.bex (T + 4) (exOp 0 (conj (.eq 1 3) (exOp 0 (cK4in A S))))))
def fClause (T c A S : Nat) : Delta0Form :=
  conj (ball S (.mem 0 (A + 1)))
   (allOp c (conj (cK0 A S) (conj (cK1 A S) (conj (cK2 S) (conj (cK3 T A S) (cK4 T A S))))))

theorem ev_fClause (env : Nat → M.Carrier) (T c A S : Nat) :
    evalDelta0 M.mem env (fClause T c A S) ↔ ClauseM (env T) (env c) (env A) (env S) := by
  simp only [fClause, cK0, cK1, cK2, cK3, cK3in, cK4, cK4in, ev_ball, ev_allOp, ev_conj, ev_imp, ev_fNat, ev_bex, ev_exOp, ev_eq, ev_mem,
    ev_biff, ev_fLook, ev_fCons, ev_bot, cz, cs]
  rfl

def Valid (T : M.Carrier) : Prop :=
  ∀ q, M.mem q T → ∀ c r, q = op M c r → ∀ A S, r = op M A S → ClauseM T c A S

def fValid (T : Nat) : Delta0Form := ball T (allOp 0 (allOp 0 (fClause (T + 5) 3 1 0)))

theorem ev_fValid (env : Nat → M.Carrier) (T : Nat) :
    evalDelta0 M.mem env (fValid T) ↔ Valid (env T) := by
  simp only [fValid, ev_ball, ev_allOp, ev_fClause, cz, cs]
  rfl

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable {M : ZFModel}

theorem Rep_all {a : M.Carrier} {e : Nat → M.Carrier} (h : Rep a e) (i : Nat) (B : M.Carrier → Prop) :
    (∀ fin p, a = op M fin p → LookV fin p (natCode M i) B) ↔ B (e i) := by
  obtain ⟨fin0, p0, ha, h1⟩ := h
  constructor
  · intro H
    exact (Rep_look ⟨fin0, p0, ha, h1⟩ ha i B).mp (H fin0 p0 ha)
  · intro hB fin p hp
    exact (Rep_look ⟨fin0, p0, ha, h1⟩ hp i B).mpr hB

theorem Rep_all2 {a : M.Carrier} {e : Nat → M.Carrier} (h : Rep a e) (i j : Nat)
    (B : M.Carrier → M.Carrier → Prop) :
    (∀ fin p, a = op M fin p → LookV fin p (natCode M i) (fun u => LookV fin p (natCode M j) (B u)))
      ↔ B (e i) (e j) := by
  obtain ⟨fin0, p0, ha, h1⟩ := h
  have hr : Rep a e := ⟨fin0, p0, ha, h1⟩
  constructor
  · intro H
    have h2 := (Rep_look hr ha i _).mp (H fin0 p0 ha)
    exact (Rep_look hr ha j _).mp h2
  · intro hB fin p hp
    exact (Rep_look hr hp i _).mpr ((Rep_look hr hp j _).mpr hB)

theorem nc_ne {k k' : Nat} (h : k ≠ k') : natCode M k ≠ natCode M k' := fun e => h (natCode_inj M e)

theorem sound (φ : Delta0Form) : ∀ (T : M.Carrier), Valid T → ∀ (A S : M.Carrier),
    M.mem (op M (codeDelta0 M φ) (op M A S)) T → ∀ a, M.mem a A → ∀ e, Rep a e →
      (M.mem a S ↔ evalDelta0 M.mem e φ) := by
  induction φ with
  | mem i j =>
    intro T hT A S hq a ha e hr
    have hc := (hT _ hq _ _ rfl A S rfl).2 _ _ rfl
    rw [(hc.1 rfl _ _ rfl a ha), Rep_all2 hr i j (fun u w => M.mem u w)]
    exact Iff.rfl
  | eq i j =>
    intro T hT A S hq a ha e hr
    have hc := (hT _ hq _ _ rfl A S rfl).2 _ _ rfl
    rw [(hc.2.1 rfl _ _ rfl a ha), Rep_all2 hr i j (fun u w => u = w)]
    exact Iff.rfl
  | bot =>
    intro T hT A S hq a ha e hr
    have hc := (hT _ hq _ _ rfl A S rfl).2 _ _ rfl
    exact ⟨fun h => hc.2.2.1 rfl a h, fun h => h.elim⟩
  | imp φ ψ ih1 ih2 =>
    intro T hT A S hq a ha e hr
    have hc := (hT _ hq _ _ rfl A S rfl).2 _ _ rfl
    obtain ⟨q1, hq1, c1', r1, rfl, rfl, A1, S1, rfl, rfl, q2, hq2, c2', r2, rfl, rfl, A2, S2, rfl, rfl,
      hS⟩ := hc.2.2.2.1 rfl _ _ rfl
    rw [hS a ha, ih1 T hT _ S1 hq1 a ha e hr, ih2 T hT _ S2 hq2 a ha e hr]
    exact Iff.rfl
  | bex b φ ih =>
    intro T hT A S hq a ha e hr
    have hc := (hT _ hq _ _ rfl A S rfl).2 _ _ rfl
    obtain ⟨q', hq', c'', r', rfl, rfl, A', S', rfl, hCL, hMS⟩ := hc.2.2.2.2 rfl _ _ rfl
    have hsub : ∀ x, M.mem x S' → M.mem x A' := (hT _ hq' _ _ rfl A' S' rfl).1
    rw [hMS a ha, Rep_all hr]
    have hCL' := (Rep_all hr b _).mp (hCL a ha)
    show _ ↔ ∃ x, M.mem x (e b) ∧ evalDelta0 M.mem (consEnv x e) φ
    constructor
    · rintro ⟨y, hy, a', ha', hcons⟩
      have hr' := Rep_cons hr hcons
      exact ⟨y, hy, (ih T hT A' S' hq' a' (hsub a' ha') _ hr').mp ha'⟩
    · rintro ⟨y, hy, hev⟩
      obtain ⟨a', ha', hcons⟩ := hCL' y hy
      have hr' := Rep_cons hr hcons
      exact ⟨y, hy, a', (ih T hT A' S' hq' a' ha' _ hr').mpr hev, hcons⟩

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable {M : ZFModel}

theorem ClauseM_mono {T T' c A S : M.Carrier} (h : ClauseM T c A S)
    (hT : ∀ q, M.mem q T → M.mem q T') : ClauseM T' c A S := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨h0, fun t r hc => ?_⟩
  obtain ⟨k0, k1, k2, k3, k4⟩ := h1 t r hc
  refine ⟨k0, k1, k2, fun ht c1 c2 hr => ?_, fun ht b c' hr => ?_⟩
  · obtain ⟨q1, hq1, c1', r1, e1, e2, A1, S1, e3, e4, q2, hq2, rest2⟩ := k3 ht c1 c2 hr
    exact ⟨q1, hT _ hq1, c1', r1, e1, e2, A1, S1, e3, e4, q2, hT _ hq2, rest2⟩
  · obtain ⟨q', hq', rest⟩ := k4 ht b c' hr
    exact ⟨q', hT _ hq', rest⟩

def Tadd (T x : M.Carrier) : M.Carrier := M.union (M.pair T (M.pair x x))

theorem mem_Tadd {q T x : M.Carrier} : M.mem q (Tadd T x) ↔ M.mem q T ∨ q = x := by
  rw [Tadd, mem_up, mem_single]

theorem Valid_empty : Valid (M := M) M.empty := fun q hq => absurd hq (M.empty_spec q)

theorem Valid_union {T1 T2 : M.Carrier} (h1 : Valid T1) (h2 : Valid T2) :
    Valid (M.union (M.pair T1 T2)) := by
  intro q hq c r hqe A S hr
  rcases mem_up.mp hq with h | h
  · exact ClauseM_mono (h1 q h c r hqe A S hr) (fun z hz => mem_up.mpr (Or.inl hz))
  · exact ClauseM_mono (h2 q h c r hqe A S hr) (fun z hz => mem_up.mpr (Or.inr hz))

theorem Valid_add {T c A S : M.Carrier} (h : Valid T)
    (hc : ClauseM (Tadd T (op M c (op M A S))) c A S) : Valid (Tadd T (op M c (op M A S))) := by
  intro q hq c' r hqe A' S' hr
  rcases mem_Tadd.mp hq with h' | rfl
  · exact ClauseM_mono (h q h' c' r hqe A' S' hr) (fun z hz => mem_Tadd.mpr (Or.inl hz))
  · obtain ⟨rfl, rfl⟩ := op_inj M hqe
    obtain ⟨rfl, rfl⟩ := op_inj M hr
    exact hc

theorem LookV_mono {fin p i : M.Carrier} {B1 B2 : M.Carrier → Prop} (h : LookV fin p i B1)
    (hB : ∀ u, B1 u → B2 u) : LookV fin p i B2 := by
  rcases h with ⟨v, hv, h⟩ | ⟨hn, h⟩
  · exact Or.inl ⟨v, hv, hB v h⟩
  · exact Or.inr ⟨hn, hB p h⟩

theorem collect_cons (a u0 : M.Carrier) (ha : ∃ fin p, a = op M fin p) :
    ∃ C, ∀ y, M.mem y u0 → ∃ a', M.mem a' C ∧ ConsM a' y a := by
  have htot : ∀ y, M.mem y u0 → ∃ out,
      evalSigma M.mem (consEnv out (consEnv y (fun _ => a))) (SigmaForm.base (fCons 0 1 2)) := by
    intro y _
    obtain ⟨out, hout⟩ := Cons_exists y ha
    exact ⟨out, (ev_fCons _ 0 1 2).mpr hout⟩
  obtain ⟨C, hC⟩ := M.collection (SigmaForm.base (fCons 0 1 2)) (fun _ => a) u0 htot
  refine ⟨C, fun y hy => ?_⟩
  obtain ⟨out, hout, h⟩ := hC y hy
  exact ⟨out, hout, (ev_fCons _ 0 1 2).mp h⟩

theorem exists_table (φ : Delta0Form) : ∀ A : M.Carrier, ∃ T, Valid T ∧
    ∃ S, M.mem (op M (codeDelta0 M φ) (op M A S)) T := by
  induction φ with
  | mem i j =>
    intro A
    let ψm : Delta0Form := allOp 0 (fLook 1 0 3 (fLook 2 1 5 (.mem 1 0)))
    let env0 : Nat → M.Carrier := consEnv (natCode M i) (fun _ => natCode M j)
    obtain ⟨S, hS⟩ := M.sepDelta0 ψm env0 A
    have hψ : ∀ a, evalDelta0 M.mem (consEnv a env0) ψm ↔ ∀ fin p, a = op M fin p →
        LookV fin p (natCode M i) (fun u => LookV fin p (natCode M j) (fun w => M.mem u w)) := by
      intro a; simp only [ψm, env0, ev_allOp, ev_fLook, ev_mem, cz, cs]
    refine ⟨Tadd M.empty (op M (codeDelta0 M (.mem i j)) (op M A S)), Valid_add Valid_empty ?_, S,
      mem_Tadd.mpr (Or.inr rfl)⟩
    refine ⟨fun a ha => ((hS a).mp ha).1, fun t r hc => ?_⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hc
    refine ⟨fun _ i' j' hij a ha => ?_, fun h => absurd h (nc_ne (by decide)),
      fun h => absurd h (nc_ne (by decide)), fun h => absurd h (nc_ne (by decide)),
      fun h => absurd h (nc_ne (by decide))⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hij
    rw [hS a, hψ a]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  | eq i j =>
    intro A
    let ψm : Delta0Form := allOp 0 (fLook 1 0 3 (fLook 2 1 5 (.eq 1 0)))
    let env0 : Nat → M.Carrier := consEnv (natCode M i) (fun _ => natCode M j)
    obtain ⟨S, hS⟩ := M.sepDelta0 ψm env0 A
    have hψ : ∀ a, evalDelta0 M.mem (consEnv a env0) ψm ↔ ∀ fin p, a = op M fin p →
        LookV fin p (natCode M i) (fun u => LookV fin p (natCode M j) (fun w => u = w)) := by
      intro a; simp only [ψm, env0, ev_allOp, ev_fLook, ev_eq, cz, cs]
    refine ⟨Tadd M.empty (op M (codeDelta0 M (.eq i j)) (op M A S)), Valid_add Valid_empty ?_, S,
      mem_Tadd.mpr (Or.inr rfl)⟩
    refine ⟨fun a ha => ((hS a).mp ha).1, fun t r hc => ?_⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hc
    refine ⟨fun h => absurd h (nc_ne (by decide)), fun _ i' j' hij a ha => ?_,
      fun h => absurd h (nc_ne (by decide)), fun h => absurd h (nc_ne (by decide)),
      fun h => absurd h (nc_ne (by decide))⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hij
    rw [hS a, hψ a]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  | bot =>
    intro A
    refine ⟨Tadd M.empty (op M (codeDelta0 M .bot) (op M A M.empty)), Valid_add Valid_empty ?_,
      M.empty, mem_Tadd.mpr (Or.inr rfl)⟩
    refine ⟨fun a ha => absurd ha (M.empty_spec a), fun t r hc => ?_⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hc
    exact ⟨fun h => absurd h (nc_ne (by decide)), fun h => absurd h (nc_ne (by decide)),
      fun _ a ha => M.empty_spec a ha, fun h => absurd h (nc_ne (by decide)),
      fun h => absurd h (nc_ne (by decide))⟩
  | imp φ ψ ih1 ih2 =>
    intro A
    obtain ⟨T1, hT1, S1, hq1⟩ := ih1 A
    obtain ⟨T2, hT2, S2, hq2⟩ := ih2 A
    let env0 : Nat → M.Carrier := consEnv S1 (fun _ => S2)
    obtain ⟨S, hS⟩ := M.sepDelta0 (.imp (.mem 0 1) (.mem 0 2)) env0 A
    let T0 := M.union (M.pair T1 T2)
    refine ⟨Tadd T0 (op M (codeDelta0 M (.imp φ ψ)) (op M A S)), Valid_add (Valid_union hT1 hT2) ?_,
      S, mem_Tadd.mpr (Or.inr rfl)⟩
    refine ⟨fun a ha => ((hS a).mp ha).1, fun t r hc => ?_⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hc
    refine ⟨fun h => absurd h (nc_ne (by decide)), fun h => absurd h (nc_ne (by decide)),
      fun h => absurd h (nc_ne (by decide)), fun _ c1 c2 hcc => ?_,
      fun h => absurd h (nc_ne (by decide))⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hcc
    refine ⟨_, mem_Tadd.mpr (Or.inl (mem_up.mpr (Or.inl hq1))), _, _, rfl, rfl, A, S1, rfl, rfl,
      _, mem_Tadd.mpr (Or.inl (mem_up.mpr (Or.inr hq2))), _, _, rfl, rfl, A, S2, rfl, rfl,
      fun a ha => ?_⟩
    rw [hS a]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  | bex b φ ih =>
    intro A
    let φ2 : Delta0Form := allOp 1 (fLook 1 0 4 (ball 0 (.bex 4 (fCons 0 1 6))))
    let env1 : Nat → M.Carrier := fun _ => natCode M b
    have hφ2 : ∀ C a, evalDelta0 M.mem (consEnv C (consEnv a env1)) φ2 ↔ ∀ fin p, a = op M fin p →
        LookV fin p (natCode M b) (fun u => ∀ y, M.mem y u → ∃ a', M.mem a' C ∧ ConsM a' y a) := by
      intro C a; simp only [φ2, env1, ev_allOp, ev_fLook, ev_ball, ev_bex, ev_fCons, cz, cs]
    have htot : ∀ a, M.mem a A → ∃ C, evalSigma M.mem (consEnv C (consEnv a env1)) (SigmaForm.base φ2) := by
      intro a _
      show ∃ C, evalDelta0 M.mem _ φ2
      by_cases hp : ∃ fin p, a = op M fin p
      · obtain ⟨fin, p, hap⟩ := hp
        by_cases hv : ∃ v, M.mem (op M (natCode M b) v) fin
        · obtain ⟨v, hv⟩ := hv
          obtain ⟨C, hC⟩ := collect_cons a v ⟨fin, p, hap⟩
          refine ⟨C, (hφ2 C a).mpr fun fin' p' h' => ?_⟩
          obtain ⟨rfl, rfl⟩ := op_inj M (hap.symm.trans h')
          exact Or.inl ⟨v, hv, hC⟩
        · obtain ⟨C, hC⟩ := collect_cons a p ⟨fin, p, hap⟩
          refine ⟨C, (hφ2 C a).mpr fun fin' p' h' => ?_⟩
          obtain ⟨rfl, rfl⟩ := op_inj M (hap.symm.trans h')
          exact Or.inr ⟨hv, hC⟩
      · exact ⟨a, (hφ2 a a).mpr fun fin p h => absurd ⟨fin, p, h⟩ hp⟩
    obtain ⟨B, hB⟩ := M.collection (SigmaForm.base φ2) env1 A htot
    let A' := M.union B
    obtain ⟨T', hT', S', hq'⟩ := ih A'
    let ψb : Delta0Form := allOp 0 (fLook 1 0 4 (.bex 0 (.bex 5 (fCons 0 1 5))))
    let env2 : Nat → M.Carrier := consEnv S' (fun _ => natCode M b)
    have hψb : ∀ a, evalDelta0 M.mem (consEnv a env2) ψb ↔ ∀ fin p, a = op M fin p →
        LookV fin p (natCode M b) (fun u => ∃ y, M.mem y u ∧ ∃ a', M.mem a' S' ∧ ConsM a' y a) := by
      intro a; simp only [ψb, env2, ev_allOp, ev_fLook, ev_bex, ev_fCons, cz, cs]
    obtain ⟨S, hS⟩ := M.sepDelta0 ψb env2 A
    refine ⟨Tadd T' (op M (codeDelta0 M (.bex b φ)) (op M A S)), Valid_add hT' ?_,
      S, mem_Tadd.mpr (Or.inr rfl)⟩
    refine ⟨fun a ha => ((hS a).mp ha).1, fun t r hc => ?_⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hc
    refine ⟨fun h => absurd h (nc_ne (by decide)), fun h => absurd h (nc_ne (by decide)),
      fun h => absurd h (nc_ne (by decide)), fun h => absurd h (nc_ne (by decide)),
      fun _ b' c' hbc => ?_⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hbc
    refine ⟨_, mem_Tadd.mpr (Or.inl hq'), _, _, rfl, rfl, A', S', rfl, fun a ha fin p hap => ?_,
      fun a ha => ?_⟩
    · obtain ⟨C, hCB, hC⟩ := hB a ha
      refine LookV_mono ((hφ2 C a).mp hC fin p hap) fun u hu y hy => ?_
      obtain ⟨a', ha', hcons⟩ := hu y hy
      exact ⟨a', (mem_union M).mpr ⟨C, hCB, ha'⟩, hcons⟩
    · rw [hS a, hψb a]
      exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

theorem d0S (φ : Delta0Form) {E : M.Carrier} {e : Nat → M.Carrier} (hr : Rep E e) :
    (∃ T, Valid T ∧ ∃ A S, M.mem (op M (codeDelta0 M φ) (op M A S)) T ∧ M.mem E A ∧ M.mem E S) ↔
      evalDelta0 M.mem e φ := by
  constructor
  · rintro ⟨T, hT, A, S, hq, hA, hS⟩
    exact (sound φ T hT A S hq E hA e hr).mp hS
  · intro h
    obtain ⟨T, hT, S, hq⟩ := exists_table φ (M.pair E E)
    have hA : M.mem E (M.pair E E) := mem_single.mpr rfl
    exact ⟨T, hT, _, S, hq, hA, (sound φ T hT _ S hq E hA e hr).mpr h⟩

theorem d0P (φ : Delta0Form) {E : M.Carrier} {e : Nat → M.Carrier} (hr : Rep E e) :
    (∀ T, Valid T → ∀ A S, M.mem (op M (codeDelta0 M φ) (op M A S)) T → M.mem E A → M.mem E S) ↔
      evalDelta0 M.mem e φ := by
  constructor
  · intro h
    obtain ⟨T, hT, S, hq⟩ := exists_table φ (M.pair E E)
    have hA : M.mem E (M.pair E E) := mem_single.mpr rfl
    exact (sound φ T hT _ S hq E hA e hr).mp (h T hT _ S hq hA)
  · intro h T hT A S hq hA
    exact (sound φ T hT A S hq E hA e hr).mpr h

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

/-! ## Operations on Lévy formulas -/

mutual
def renS : ∀ {n : Nat}, (Nat → Nat) → SigmaForm n → SigmaForm n
  | _, ρ, .base φ => .base (ren ρ φ)
  | _, ρ, .ofPi ψ => .ofPi (renP ρ ψ)
  | _, ρ, .ex φ => .ex (renS (lift ρ) φ)
def renP : ∀ {n : Nat}, (Nat → Nat) → PiForm n → PiForm n
  | _, ρ, .base φ => .base (ren ρ φ)
  | _, ρ, .ofSigma φ => .ofSigma (renS ρ φ)
  | _, ρ, .all ψ => .all (renP (lift ρ) ψ)
end

mutual
def conjS : ∀ {n : Nat}, Delta0Form → SigmaForm n → SigmaForm n
  | _, δ, .base φ => .base (conj δ φ)
  | _, δ, .ofPi ψ => .ofPi (conjP δ ψ)
  | _, δ, .ex φ => .ex (conjS (ren Nat.succ δ) φ)
def conjP : ∀ {n : Nat}, Delta0Form → PiForm n → PiForm n
  | _, δ, .base φ => .base (conj δ φ)
  | _, δ, .ofSigma φ => .ofSigma (conjS δ φ)
  | _, δ, .all ψ => .all (conjP (ren Nat.succ δ) ψ)
end

mutual
def implS : ∀ {n : Nat}, Delta0Form → SigmaForm n → SigmaForm n
  | _, δ, .base φ => .base (.imp δ φ)
  | _, δ, .ofPi ψ => .ofPi (implP δ ψ)
  | _, δ, .ex φ => .ex (implS (ren Nat.succ δ) φ)
def implP : ∀ {n : Nat}, Delta0Form → PiForm n → PiForm n
  | _, δ, .base φ => .base (.imp δ φ)
  | _, δ, .ofSigma φ => .ofSigma (implS δ φ)
  | _, δ, .all ψ => .all (implP (ren Nat.succ δ) ψ)
end

mutual
def negS : ∀ {n : Nat}, SigmaForm n → PiForm n
  | _, .base φ => .base (neg φ)
  | _, .ofPi ψ => .ofSigma (negP ψ)
  | _, .ex φ => .all (negS φ)
def negP : ∀ {n : Nat}, PiForm n → SigmaForm n
  | _, .base φ => .base (neg φ)
  | _, .ofSigma φ => .ofPi (negS φ)
  | _, .all ψ => .ex (negP ψ)
end

mutual
def liftS : ∀ {n : Nat}, SigmaForm n → SigmaForm (n + 1)
  | _, .base φ => .ofPi (.base φ)
  | _, .ofPi ψ => .ofPi (liftP ψ)
  | _, .ex φ => .ex (liftS φ)
def liftP : ∀ {n : Nat}, PiForm n → PiForm (n + 1)
  | _, .base φ => .ofSigma (.base φ)
  | _, .ofSigma φ => .ofSigma (liftS φ)
  | _, .all ψ => .all (liftP ψ)
end

section
variable {M : Type} (mem : M → M → Prop)

mutual
theorem ev_renS : ∀ {n : Nat} (φ : SigmaForm n) (ρ : Nat → Nat) (env : Nat → M),
    evalSigma mem env (renS ρ φ) ↔ evalSigma mem (fun k => env (ρ k)) φ
  | _, .base φ, ρ, env => ev_ren mem φ ρ env
  | _, .ofPi ψ, ρ, env => ev_renP ψ ρ env
  | _, .ex φ, ρ, env => by
    show (∃ x, evalSigma mem (consEnv x env) (renS (lift ρ) φ)) ↔
      ∃ x, evalSigma mem (consEnv x (fun k => env (ρ k))) φ
    simp only [ev_renS φ (lift ρ), cons_lift]
theorem ev_renP : ∀ {n : Nat} (ψ : PiForm n) (ρ : Nat → Nat) (env : Nat → M),
    evalPi mem env (renP ρ ψ) ↔ evalPi mem (fun k => env (ρ k)) ψ
  | _, .base φ, ρ, env => ev_ren mem φ ρ env
  | _, .ofSigma φ, ρ, env => ev_renS φ ρ env
  | _, .all ψ, ρ, env => by
    show (∀ x, evalPi mem (consEnv x env) (renP (lift ρ) ψ)) ↔
      ∀ x, evalPi mem (consEnv x (fun k => env (ρ k))) ψ
    simp only [ev_renP ψ (lift ρ), cons_lift]
end

variable (hne : Nonempty M)
include hne

mutual
theorem ev_conjS : ∀ {n : Nat} (φ : SigmaForm n) (δ : Delta0Form) (env : Nat → M),
    evalSigma mem env (conjS δ φ) ↔ evalDelta0 mem env δ ∧ evalSigma mem env φ
  | _, .base φ, δ, env => ev_conj mem env δ φ
  | _, .ofPi ψ, δ, env => ev_conjP ψ δ env
  | _, .ex φ, δ, env => by
    show (∃ x, evalSigma mem (consEnv x env) (conjS (ren Nat.succ δ) φ)) ↔
      evalDelta0 mem env δ ∧ ∃ x, evalSigma mem (consEnv x env) φ
    simp only [ev_conjS φ, ev_sh]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨h1, x, h2⟩, fun ⟨h1, x, h2⟩ => ⟨x, h1, h2⟩⟩
theorem ev_conjP : ∀ {n : Nat} (ψ : PiForm n) (δ : Delta0Form) (env : Nat → M),
    evalPi mem env (conjP δ ψ) ↔ evalDelta0 mem env δ ∧ evalPi mem env ψ
  | _, .base φ, δ, env => ev_conj mem env δ φ
  | _, .ofSigma φ, δ, env => ev_conjS φ δ env
  | _, .all ψ, δ, env => by
    show (∀ x, evalPi mem (consEnv x env) (conjP (ren Nat.succ δ) ψ)) ↔
      evalDelta0 mem env δ ∧ ∀ x, evalPi mem (consEnv x env) ψ
    simp only [ev_conjP ψ, ev_sh]
    obtain ⟨x0⟩ := hne
    exact ⟨fun h => ⟨(h x0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
end

mutual
theorem ev_implS : ∀ {n : Nat} (φ : SigmaForm n) (δ : Delta0Form) (env : Nat → M),
    evalSigma mem env (implS δ φ) ↔ (evalDelta0 mem env δ → evalSigma mem env φ)
  | _, .base φ, δ, env => Iff.rfl
  | _, .ofPi ψ, δ, env => ev_implP ψ δ env
  | _, .ex φ, δ, env => by
    show (∃ x, evalSigma mem (consEnv x env) (implS (ren Nat.succ δ) φ)) ↔
      (evalDelta0 mem env δ → ∃ x, evalSigma mem (consEnv x env) φ)
    simp only [ev_implS φ, ev_sh]
    obtain ⟨x0⟩ := hne
    constructor
    · rintro ⟨x, h⟩ h1; exact ⟨x, h h1⟩
    · intro h
      by_cases h1 : evalDelta0 mem env δ
      · obtain ⟨x, hx⟩ := h h1; exact ⟨x, fun _ => hx⟩
      · exact ⟨x0, fun h2 => absurd h2 h1⟩
theorem ev_implP : ∀ {n : Nat} (ψ : PiForm n) (δ : Delta0Form) (env : Nat → M),
    evalPi mem env (implP δ ψ) ↔ (evalDelta0 mem env δ → evalPi mem env ψ)
  | _, .base φ, δ, env => Iff.rfl
  | _, .ofSigma φ, δ, env => ev_implS φ δ env
  | _, .all ψ, δ, env => by
    show (∀ x, evalPi mem (consEnv x env) (implP (ren Nat.succ δ) ψ)) ↔
      (evalDelta0 mem env δ → ∀ x, evalPi mem (consEnv x env) ψ)
    simp only [ev_implP ψ, ev_sh]
    exact ⟨fun h h1 x => h x h1, fun h x h1 => h h1 x⟩
end

end

section
variable {M : Type} (mem : M → M → Prop)

mutual
theorem ev_negS : ∀ {n : Nat} (φ : SigmaForm n) (env : Nat → M),
    evalPi mem env (negS φ) ↔ ¬ evalSigma mem env φ
  | _, .base φ, env => Iff.rfl
  | _, .ofPi ψ, env => ev_negP ψ env
  | _, .ex φ, env => by
    show (∀ x, evalPi mem (consEnv x env) (negS φ)) ↔ ¬ ∃ x, evalSigma mem (consEnv x env) φ
    simp only [ev_negS φ]
    exact ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩
theorem ev_negP : ∀ {n : Nat} (ψ : PiForm n) (env : Nat → M),
    evalSigma mem env (negP ψ) ↔ ¬ evalPi mem env ψ
  | _, .base φ, env => Iff.rfl
  | _, .ofSigma φ, env => ev_negS φ env
  | _, .all ψ, env => by
    show (∃ x, evalSigma mem (consEnv x env) (negP ψ)) ↔ ¬ ∀ x, evalPi mem (consEnv x env) ψ
    simp only [ev_negP ψ]
    exact ⟨fun ⟨x, hx⟩ h => hx (h x), fun h => Classical.byContradiction fun h1 =>
      h fun x => Classical.byContradiction fun h2 => h1 ⟨x, h2⟩⟩
end

mutual
theorem ev_liftS : ∀ {n : Nat} (φ : SigmaForm n) (env : Nat → M),
    evalSigma mem env (liftS φ) ↔ evalSigma mem env φ
  | _, .base φ, env => Iff.rfl
  | _, .ofPi ψ, env => ev_liftP ψ env
  | _, .ex φ, env => by
    show (∃ x, evalSigma mem (consEnv x env) (liftS φ)) ↔ ∃ x, evalSigma mem (consEnv x env) φ
    simp only [ev_liftS φ]
theorem ev_liftP : ∀ {n : Nat} (ψ : PiForm n) (env : Nat → M),
    evalPi mem env (liftP ψ) ↔ evalPi mem env ψ
  | _, .base φ, env => Iff.rfl
  | _, .ofSigma φ, env => ev_liftS φ env
  | _, .all ψ, env => by
    show (∀ x, evalPi mem (consEnv x env) (liftP ψ)) ↔ ∀ x, evalPi mem (consEnv x env) ψ
    simp only [ev_liftP ψ]
end

end

end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable {M : ZFModel}

/-! ### Chains of environment extensions -/

def ChainM (s E k E' : M.Carrier) : Prop :=
  (∃ q, M.mem q s ∧ ∃ k' r, q = op M k' r ∧ k' = k ∧ ∃ E'' y'', r = op M E'' y'' ∧ E'' = E') ∧
  ∀ q, M.mem q s → ∀ j r, q = op M j r → ∀ Ej yj, r = op M Ej yj →
    ((j = M.empty → Ej = E) ∧ (¬ j = M.empty → ∃ j0, M.mem j0 j ∧ j = vSucc M j0 ∧
      ∃ q0, M.mem q0 s ∧ ∃ j0' r0, q0 = op M j0' r0 ∧ j0' = j0 ∧ ∃ E0 y0, r0 = op M E0 y0 ∧
        ConsM Ej yj E0))

def fChain (s E k E' : Nat) : Delta0Form :=
  conj (.bex s (exOp 0 (conj (.eq 1 (k + 3)) (exOp 0 (.eq 1 (E' + 5))))))
    (ball s (allOp 0 (allOp 0 (conj (.imp (fEmpty 3) (.eq 1 (E + 5)))
      (.imp (neg (fEmpty 3)) (.bex 3 (conj (fSucc 4 0) (.bex (s + 6) (exOp 0 (conj (.eq 1 3)
        (exOp 0 (fCons 7 6 1))))))))))))

theorem ev_fChain (env : Nat → M.Carrier) (s E k E' : Nat) :
    evalDelta0 M.mem env (fChain s E k E') ↔ ChainM (env s) (env E) (env k) (env E') := by
  simp only [fChain, ev_conj, ev_bex, ev_exOp, ev_eq, ev_ball, ev_allOp, ev_imp, ev_fEmpty, ev_neg,
    ev_fSucc, ev_fCons, cz, cs]
  rfl

def ExtM : Nat → (Nat → M.Carrier) → (Nat → M.Carrier) → Prop
  | 0, e, e' => e' = e
  | k + 1, e, e' => ∃ x, ExtM k (consEnv x e) e'

theorem ExtM_succ' : ∀ (k : Nat) (e e' : Nat → M.Carrier),
    ExtM (k + 1) e e' ↔ ∃ e'' y, ExtM k e e'' ∧ e' = consEnv y e''
  | 0, e, e' => by
    show (∃ x, e' = consEnv x e) ↔ ∃ e'' y, e'' = e ∧ e' = consEnv y e''
    exact ⟨fun ⟨x, h⟩ => ⟨e, x, rfl, h⟩, fun ⟨_, y, rfl, h⟩ => ⟨y, h⟩⟩
  | k + 1, e, e' => by
    show (∃ x, ExtM (k + 1) (consEnv x e) e') ↔ ∃ e'' y, (∃ x, ExtM k (consEnv x e) e'') ∧ e' = consEnv y e''
    simp only [ExtM_succ' k]
    exact ⟨fun ⟨x, e'', y, h1, h2⟩ => ⟨e'', y, ⟨x, h1⟩, h2⟩, fun ⟨e'', y, ⟨x, h1⟩, h2⟩ => ⟨x, e'', y, h1, h2⟩⟩

theorem chain_sound {s E E' : M.Carrier} {e : Nat → M.Carrier} (m : Nat) (h : ChainM s E (natCode M m) E')
    (hr : Rep E e) : ∃ e', ExtM m e e' ∧ Rep E' e' := by
  have key : ∀ m Ej yj, M.mem (op M (natCode M m) (op M Ej yj)) s → ∃ e', ExtM m e e' ∧ Rep Ej e' := by
    intro m
    induction m with
    | zero =>
      intro Ej yj hq
      have := (h.2 _ hq _ _ rfl Ej yj rfl).1 rfl
      subst this
      exact ⟨e, rfl, hr⟩
    | succ m ih =>
      intro Ej yj hq
      obtain ⟨j0, hj0, hjs, q0, hq0, j0', r0, rfl, rfl, E0, y0, rfl, hcons⟩ :=
        (h.2 _ hq _ _ rfl Ej yj rfl).2 (natCode_ne_empty M m)
      have := pred_natCode M hj0 hjs
      subst this
      obtain ⟨e'', h1, h2⟩ := ih E0 y0 hq0
      exact ⟨consEnv yj e'', (ExtM_succ' m e _).mpr ⟨e'', yj, h1, rfl⟩, Rep_cons h2 hcons⟩
  obtain ⟨q, hq, k', r, rfl, rfl, E'', y'', rfl, rfl⟩ := h.1
  exact key m E'' y'' hq

theorem chain_complete {E : M.Carrier} {e : Nat → M.Carrier} (hr : Rep E e) : ∀ (m : Nat) (e' : Nat → M.Carrier),
    ExtM m e e' → ∃ s E', ChainM s E (natCode M m) E' ∧ Rep E' e' := by
  intro m
  induction m with
  | zero =>
    intro e' he
    have : e' = e := he
    subst this
    refine ⟨M.pair (op M M.empty (op M E E)) (op M M.empty (op M E E)), E, ⟨⟨_, mem_single.mpr rfl, _, _,
      rfl, rfl, E, E, rfl, rfl⟩, ?_⟩, hr⟩
    intro q hq j r hqe Ej yj hr'
    rw [mem_single.mp hq] at hqe
    obtain ⟨rfl, rfl⟩ := op_inj M hqe
    obtain ⟨rfl, rfl⟩ := op_inj M hr'
    exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | succ m ih =>
    intro e' he
    obtain ⟨e'', y, h1, rfl⟩ := (ExtM_succ' m e e').mp he
    obtain ⟨s0, E0, hc0, hr0⟩ := ih e'' h1
    have hp : ∃ fin p, E0 = op M fin p := by
      obtain ⟨fin, p, h, -⟩ := hr0
      exact ⟨fin, p, h⟩
    obtain ⟨E1, hcons⟩ := Cons_exists y hp
    obtain ⟨qf, hqf, k', rf, rfl, rfl, E'', y'', rfl, rfl⟩ := hc0.1
    refine ⟨Tadd s0 (op M (natCode M (m + 1)) (op M E1 y)), E1,
      ⟨⟨_, mem_Tadd.mpr (Or.inr rfl), _, _, rfl, rfl, E1, y, rfl, rfl⟩, ?_⟩, Rep_cons hr0 hcons⟩
    intro q hq j r hqe Ej yj hr'
    rcases mem_Tadd.mp hq with hq | rfl
    · obtain ⟨c1, c2⟩ := hc0.2 q hq j r hqe Ej yj hr'
      refine ⟨c1, fun hj => ?_⟩
      obtain ⟨j0, hj0, hjs, q0, hq0, rest⟩ := c2 hj
      exact ⟨j0, hj0, hjs, q0, mem_Tadd.mpr (Or.inl hq0), rest⟩
    · obtain ⟨rfl, rfl⟩ := op_inj M hqe
      obtain ⟨rfl, rfl⟩ := op_inj M hr'
      refine ⟨fun h => absurd h (natCode_ne_empty M m), fun _ => ⟨natCode M m,
        (mem_natCode M).mpr ⟨m, Nat.lt_succ_self m, rfl⟩, rfl, _, mem_Tadd.mpr (Or.inl hqf), _, _, rfl, rfl,
        _, _, rfl, hcons⟩⟩

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

section
variable {M : ZFModel}

theorem evS_ext : ∀ {n : Nat} (φ : SigmaForm (n + 1)) (e : Nat → M.Carrier),
    evalSigma M.mem e φ ↔ ∃ e', ExtM (numEx φ) e e' ∧ evalPi M.mem e' (matrixSigma φ)
  | _, .ofPi ψ, e => by
    simp only [numEx, matrixSigma, evalSigma, ExtM]
    show evalPi M.mem e ψ ↔ ∃ e', e' = e ∧ evalPi M.mem e' ψ
    exact ⟨fun h => ⟨e, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | _, .ex φ, e => by
    simp only [numEx, matrixSigma, evalSigma, ExtM]
    show (∃ x, evalSigma M.mem (consEnv x e) φ) ↔
      ∃ e', (∃ x, ExtM (numEx φ) (consEnv x e) e') ∧ evalPi M.mem e' (matrixSigma φ)
    simp only [evS_ext φ]
    exact ⟨fun ⟨x, e', h1, h2⟩ => ⟨e', ⟨x, h1⟩, h2⟩, fun ⟨e', ⟨x, h1⟩, h2⟩ => ⟨x, e', h1, h2⟩⟩

theorem evP_ext : ∀ {n : Nat} (ψ : PiForm (n + 1)) (e : Nat → M.Carrier),
    evalPi M.mem e ψ ↔ ∀ e', ExtM (numAll ψ) e e' → evalSigma M.mem e' (matrixPi ψ)
  | _, .ofSigma φ, e => by
    simp only [numAll, matrixPi, evalPi, ExtM]
    show evalSigma M.mem e φ ↔ ∀ e', e' = e → evalSigma M.mem e' φ
    exact ⟨fun h _ h1 => h1 ▸ h, fun h => h e rfl⟩
  | _, .all ψ, e => by
    simp only [numAll, matrixPi, evalPi, ExtM]
    show (∀ x, evalPi M.mem (consEnv x e) ψ) ↔
      ∀ e', (∃ x, ExtM (numAll ψ) (consEnv x e) e') → evalSigma M.mem e' (matrixPi ψ)
    simp only [evP_ext ψ]
    exact ⟨fun h e' ⟨x, h1⟩ => h x e' h1, fun h x e' h1 => h e' ⟨x, h1⟩⟩

theorem codeS_eq {n : Nat} (φ : SigmaForm (n + 1)) :
    codeSigma M φ = op M (natCode M (numEx φ)) (codePi M (matrixSigma φ)) := by
  cases φ <;> rfl

theorem codeP_eq {n : Nat} (ψ : PiForm (n + 1)) :
    codePi M ψ = op M (natCode M (numAll ψ)) (codeSigma M (matrixPi ψ)) := by
  cases ψ <;> rfl

/-! ### The satisfaction predicates -/

def D1 (z s E' T : M.Carrier) : Prop :=
  ∃ x E, z = op M x E ∧ ∃ k c0, x = op M k c0 ∧ ChainM s E k E' ∧ Valid T ∧
    ∃ q, M.mem q T ∧ ∃ c' r, q = op M c' r ∧ c' = c0 ∧ ∃ A S, r = op M A S ∧ M.mem E' A ∧ M.mem E' S

def P1 (z s E' T : M.Carrier) : Prop :=
  ∀ x E, z = op M x E → ∀ k c0, x = op M k c0 → ChainM s E k E' → Valid T →
    ∀ q, M.mem q T → ∀ c' r, q = op M c' r → c' = c0 → ∀ A S, r = op M A S → M.mem E' A → M.mem E' S

def D2 (z s E' w : M.Carrier) : Prop :=
  ∃ x E, z = op M x E ∧ ∃ k cP, x = op M k cP ∧ ChainM s E k E' ∧ w = op M cP E'

variable (M) in
def sat : Nat → (M.Carrier → Prop) × (M.Carrier → Prop)
  | 0 => (fun z => ∃ s E' T, D1 z s E' T, fun z => ∀ s E' T, P1 z s E' T)
  | n + 1 => (fun z => ∃ s E' w, D2 z s E' w ∧ (sat n).2 w,
              fun z => ∀ s E' w, D2 z s E' w → (sat n).1 w)

end

def δ1 : Delta0Form :=
  exOp 3 (exOp 1 (conj (fChain 6 2 1 5) (conj (fValid 4) (.bex 4 (exOp 0 (conj (.eq 1 3)
    (exOp 0 (conj (.mem 10 1) (.mem 10 0)))))))))
def δP1 : Delta0Form :=
  allOp 3 (allOp 1 (.imp (fChain 6 2 1 5) (.imp (fValid 4) (ball 4 (allOp 0 (.imp (.eq 1 3)
    (allOp 0 (.imp (.mem 10 1) (.mem 10 0)))))))))
def δ2 : Delta0Form := exOp 3 (exOp 1 (conj (fChain 6 2 1 5) (fOp 4 0 5)))

structure Lv (n : Nat) where
  s : SigmaForm (n + 1)
  p : PiForm (n + 1)

def lv : (n : Nat) → Lv n
  | 0 => ⟨.ex (.ex (.ex (.ofPi (.base δ1)))), .all (.all (.all (.ofSigma (.base δP1))))⟩
  | n + 1 => ⟨.ex (.ex (.ex (.ofPi (conjP δ2 (renP (fun _ => 0) (lv n).p))))),
              .all (.all (.all (.ofSigma (implS δ2 (renS (fun _ => 0) (lv n).s)))))⟩

section
variable {M : ZFModel}

theorem ev_δ1 (env : Nat → M.Carrier) :
    evalDelta0 M.mem env δ1 ↔ D1 (env 3) (env 2) (env 1) (env 0) := by
  simp only [δ1, ev_exOp, ev_conj, ev_fChain, ev_fValid, ev_bex, ev_eq, ev_mem, cz, cs]
  rfl

theorem ev_δP1 (env : Nat → M.Carrier) :
    evalDelta0 M.mem env δP1 ↔ P1 (env 3) (env 2) (env 1) (env 0) := by
  simp only [δP1, ev_allOp, ev_imp, ev_fChain, ev_fValid, ev_ball, ev_eq, ev_mem, cz, cs]
  rfl

theorem ev_δ2 (env : Nat → M.Carrier) :
    evalDelta0 M.mem env δ2 ↔ D2 (env 3) (env 2) (env 1) (env 0) := by
  simp only [δ2, ev_exOp, ev_conj, ev_fChain, ev_fOp, cz, cs]
  rfl

theorem ev_lv : ∀ (n : Nat) (env : Nat → M.Carrier),
    (evalSigma M.mem env (lv n).s ↔ (sat M n).1 (env 0)) ∧
    (evalPi M.mem env (lv n).p ↔ (sat M n).2 (env 0))
  | 0, env => by
    constructor
    · show (∃ s E' T, evalDelta0 M.mem (consEnv T (consEnv E' (consEnv s env))) δ1) ↔ _
      simp only [ev_δ1, cz, cs]
      rfl
    · show (∀ s E' T, evalDelta0 M.mem (consEnv T (consEnv E' (consEnv s env))) δP1) ↔ _
      simp only [ev_δP1, cz, cs]
      rfl
  | n + 1, env => by
    have hne : Nonempty M.Carrier := ⟨M.empty⟩
    constructor
    · show (∃ s E' w, evalPi M.mem (consEnv w (consEnv E' (consEnv s env)))
          (conjP δ2 (renP (fun _ => 0) (lv n).p))) ↔ _
      simp only [ev_conjP M.mem hne, ev_renP, ev_δ2, (ev_lv n _).2, cz, cs]
      rfl
    · show (∀ s E' w, evalSigma M.mem (consEnv w (consEnv E' (consEnv s env)))
          (implS δ2 (renS (fun _ => 0) (lv n).s))) ↔ _
      simp only [ev_implS M.mem hne, ev_renS, ev_δ2, (ev_lv n _).1, cz, cs]
      rfl

theorem corr : ∀ n : Nat,
    (∀ (φ : SigmaForm (n + 1)) (E : M.Carrier) (e : Nat → M.Carrier), Rep E e →
      ((sat M n).1 (op M (codeSigma M φ) E) ↔ evalSigma M.mem e φ)) ∧
    (∀ (ψ : PiForm (n + 1)) (E : M.Carrier) (e : Nat → M.Carrier), Rep E e →
      ((sat M n).2 (op M (codePi M ψ) E) ↔ evalPi M.mem e ψ))
  | 0 => by
    constructor
    · intro φ E e hr
      rw [evS_ext, codeS_eq]
      generalize numEx φ = m
      generalize matrixSigma φ = ψ0
      cases ψ0 with
      | base δ =>
        show (∃ s E' T, D1 _ s E' T) ↔ ∃ e', ExtM m e e' ∧ evalDelta0 M.mem e' δ
        constructor
        · rintro ⟨s, E', T, x, E0, hz, k, c0, rfl, hch, hT, q, hq, c', r, rfl, rfl, A, S, rfl, hA, hS⟩
          obtain ⟨h1, rfl⟩ := op_inj M hz
          obtain ⟨rfl, rfl⟩ := op_inj M h1
          obtain ⟨e', hext, hr'⟩ := chain_sound m hch hr
          exact ⟨e', hext, (sound δ T hT A S hq E' hA e' hr').mp hS⟩
        · rintro ⟨e', hext, hev⟩
          obtain ⟨s, E', hch, hr'⟩ := chain_complete hr m e' hext
          obtain ⟨T, hT, S, hq⟩ := exists_table δ (M.pair E' E')
          have hA : M.mem E' (M.pair E' E') := mem_single.mpr rfl
          exact ⟨s, E', T, _, E, rfl, _, _, rfl, hch, hT, _, hq, _, _, rfl, rfl, _, S, rfl, hA,
            (sound δ T hT _ S hq E' hA e' hr').mpr hev⟩
    · intro ψ E e hr
      rw [evP_ext, codeP_eq]
      generalize numAll ψ = m
      generalize matrixPi ψ = φ0
      cases φ0 with
      | base δ =>
        show (∀ s E' T, P1 _ s E' T) ↔ ∀ e', ExtM m e e' → evalDelta0 M.mem e' δ
        constructor
        · intro h e' hext
          obtain ⟨s, E', hch, hr'⟩ := chain_complete hr m e' hext
          obtain ⟨T, hT, S, hq⟩ := exists_table δ (M.pair E' E')
          have hA : M.mem E' (M.pair E' E') := mem_single.mpr rfl
          exact (sound δ T hT _ S hq E' hA e' hr').mp
            (h s E' T _ E rfl _ _ rfl hch hT _ hq _ _ rfl rfl _ S rfl hA)
        · intro h s E' T x E0 hz k c0 hx hch hT q hq c' r hqr hc A S hr2 hA
          subst hqr; subst hc; subst hr2; subst hx
          obtain ⟨h1, rfl⟩ := op_inj M hz
          obtain ⟨rfl, rfl⟩ := op_inj M h1
          obtain ⟨e', hext, hr'⟩ := chain_sound m hch hr
          exact (sound δ T hT A S hq E' hA e' hr').mpr (h e' hext)
  | n + 1 => by
    obtain ⟨ihS, ihP⟩ := corr n
    constructor
    · intro φ E e hr
      rw [evS_ext, codeS_eq]
      generalize numEx φ = m
      generalize matrixSigma φ = ψ
      show (∃ s E' w, D2 _ s E' w ∧ (sat M n).2 w) ↔ _
      constructor
      · rintro ⟨s, E', w, ⟨x, E0, hz, k, cP, rfl, hch, rfl⟩, hw⟩
        obtain ⟨h1, rfl⟩ := op_inj M hz
        obtain ⟨rfl, rfl⟩ := op_inj M h1
        obtain ⟨e', hext, hr'⟩ := chain_sound m hch hr
        exact ⟨e', hext, (ihP ψ E' e' hr').mp hw⟩
      · rintro ⟨e', hext, hev⟩
        obtain ⟨s, E', hch, hr'⟩ := chain_complete hr m e' hext
        exact ⟨s, E', _, ⟨_, E, rfl, _, _, rfl, hch, rfl⟩, (ihP ψ E' e' hr').mpr hev⟩
    · intro ψ E e hr
      rw [evP_ext, codeP_eq]
      generalize numAll ψ = m
      generalize matrixPi ψ = φ
      show (∀ s E' w, D2 _ s E' w → (sat M n).1 w) ↔ _
      constructor
      · intro h e' hext
        obtain ⟨s, E', hch, hr'⟩ := chain_complete hr m e' hext
        exact (ihS φ E' e' hr').mp (h s E' _ ⟨_, E, rfl, _, _, rfl, hch, rfl⟩)
      · rintro h s E' w ⟨x, E0, hz, k, cS, rfl, hch, rfl⟩
        obtain ⟨h1, rfl⟩ := op_inj M hz
        obtain ⟨rfl, rfl⟩ := op_inj M h1
        obtain ⟨e', hext, hr'⟩ := chain_sound m hch hr
        exact (ihS φ E' e' hr').mpr (h e' hext)

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

def fPairEnv (E x p : Nat) : Delta0Form :=
  exOp E (conj (.eq 0 (p + 2)) (.bex 1 (conj (fPair 2 0 0) (exOp 0 (conj (fEmpty 1) (.eq 0 (x + 5)))))))

def rG : Nat → Nat
  | 0 => 2
  | 1 => 3
  | _ + 2 => 1
def rS : Nat → Nat
  | 0 => 2
  | _ + 1 => 0
def rD : Nat → Nat
  | 0 => 0
  | k + 1 => k + 2
def rU : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => k + 1

/-- `y` is `op (codeOf x) (pairEnv x (paramOf x))` for `x = op code param`. -/
def δd : Delta0Form := exOp 1 (exOp 2 (conj (.eq 1 3) (fPairEnv 0 5 2)))
/-- The reduction graph with parameter `op c p`. -/
def δG : Delta0Form := exOp 2 (exOp 2 (conj (.eq 1 3) (fPairEnv 0 5 2)))

def sat0S : SigmaForm 1 :=
  .ex (.ofPi (.base (exOp 1 (conj (fValid 2) (.bex 2 (exOp 0 (conj (.eq 1 4)
    (exOp 0 (conj (.mem 5 1) (.mem 5 0))))))))))
def sat0P : PiForm 1 :=
  .all (.ofSigma (.base (allOp 1 (.imp (fValid 2) (ball 2 (allOp 0 (.imp (.eq 1 4)
    (allOp 0 (.imp (.mem 5 1) (.mem 5 0))))))))))

section
variable {M : ZFModel}

theorem ev_fPairEnv (env : Nat → M.Carrier) (E x p : Nat) :
    evalDelta0 M.mem env (fPairEnv E x p) ↔ env E = pairEnv M (env x) (env p) := by
  simp only [fPairEnv, ev_exOp, ev_conj, ev_eq, ev_bex, ev_fPair, ev_fEmpty, cz, cs]
  constructor
  · rintro ⟨f, p', hE, rfl, q, -, rfl, e0, x', rfl, rfl, rfl⟩
    exact hE
  · intro h
    exact ⟨_, _, h, rfl, _, mem_single.mpr rfl, rfl, _, _, rfl, rfl, rfl⟩

theorem Rep_pairEnv (x p : M.Carrier) : Rep (pairEnv M x p) (consEnv x (fun _ => p)) := by
  refine ⟨_, p, rfl, fun q hq => ⟨0, mem_single.mp hq⟩, fun i => ?_⟩
  cases i with
  | zero => exact Or.inl ⟨x, mem_single.mpr rfl⟩
  | succ i => exact Or.inr rfl

theorem ev_δd (y x : M.Carrier) (env : Nat → M.Carrier) :
    evalDelta0 M.mem (consEnv y (consEnv x env)) δd ↔
      ∃ a b, x = op M a b ∧ y = op M a (pairEnv M x b) := by
  simp only [δd, ev_exOp, ev_conj, ev_eq, ev_fPairEnv, cz, cs]
  constructor
  · rintro ⟨a, b, hx, a', E, hy, h1, rfl⟩
    subst h1
    exact ⟨_, b, hx, hy⟩
  · rintro ⟨a, b, hx, hy⟩
    exact ⟨a, b, hx, a, _, hy, rfl, rfl⟩

theorem ev_δG (y x P : M.Carrier) :
    evalDelta0 M.mem (consEnv y (consEnv x (fun _ => P))) δG ↔
      ∃ c p, P = op M c p ∧ y = op M c (pairEnv M x p) := by
  simp only [δG, ev_exOp, ev_conj, ev_eq, ev_fPairEnv, cz, cs]
  constructor
  · rintro ⟨c, p, hP, c', E, hy, h1, rfl⟩
    subst h1
    exact ⟨_, p, hP, hy⟩
  · rintro ⟨c, p, hP, hy⟩
    exact ⟨c, p, hP, c, _, hy, rfl, rfl⟩

theorem satS_def (n : Nat) : IsSigmaDef M (n + 1) (sat M n).1 :=
  ⟨(lv n).s, M.empty, fun x => ((ev_lv (M := M) n (consEnv x (fun _ => M.empty))).1).symm⟩

theorem satP_def (n : Nat) : IsPiDef M (n + 1) (sat M n).2 :=
  ⟨(lv n).p, M.empty, fun x => ((ev_lv (M := M) n (consEnv x (fun _ => M.empty))).2).symm⟩

theorem red_graph (c p : M.Carrier) (x y : M.Carrier) :
    evalDelta0 M.mem (consEnv y (consEnv x (fun _ => op M c p))) δG ↔ y = op M c (pairEnv M x p) := by
  rw [ev_δG]
  constructor
  · rintro ⟨c', p', hP, rfl⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hP
    rfl
  · intro h; exact ⟨c, p, rfl, h⟩

theorem satS_red (n : Nat) (A : M.Carrier → Prop) (hA : IsSigmaDef M (n + 1) A) :
    Delta0ManyOneReduces M A (sat M n).1 := by
  obtain ⟨φ, p, h⟩ := hA
  refine ⟨fun x => op M (codeSigma M φ) (pairEnv M x p), δG, op M (codeSigma M φ) p,
    fun x y => red_graph _ _ x y, fun x => ?_⟩
  rw [h x, ((corr n).1 φ _ _ (Rep_pairEnv x p))]

theorem satP_red (n : Nat) (A : M.Carrier → Prop) (hA : IsPiDef M (n + 1) A) :
    Delta0ManyOneReduces M A (sat M n).2 := by
  obtain ⟨ψ, p, h⟩ := hA
  refine ⟨fun x => op M (codePi M ψ) (pairEnv M x p), δG, op M (codePi M ψ) p,
    fun x y => red_graph _ _ x y, fun x => ?_⟩
  rw [h x, ((corr n).2 ψ _ _ (Rep_pairEnv x p))]

theorem envG (b a y x P : M.Carrier) :
    (fun k => consEnv b (consEnv a (consEnv y (consEnv x (fun _ => P)))) (rG k)) =
      consEnv y (consEnv x (fun _ => a)) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

theorem envS (b a y x P : M.Carrier) :
    (fun k => consEnv b (consEnv a (consEnv y (consEnv x (fun _ => P)))) (rS k)) =
      consEnv y (fun _ => b) := by
  funext k; cases k <;> rfl

theorem envD (y x q : M.Carrier) :
    (fun k => consEnv y (consEnv x (fun _ => q)) (rD k)) = consEnv y (fun _ => q) := by
  funext k; cases k <;> rfl

theorem composeS {n : Nat} {U A : M.Carrier → Prop} (hU : IsSigmaDef M (n + 1) U)
    (hr : Delta0ManyOneReduces M A U) : IsSigmaDef M (n + 1) A := by
  have hne : Nonempty M.Carrier := ⟨M.empty⟩
  obtain ⟨σ, q, hσ⟩ := hU
  obtain ⟨f, G, pf, hG, hA⟩ := hr
  refine ⟨.ex (.ex (.ex (conjS (conj (fOp 4 1 0) (ren rG G)) (renS rS σ)))), op M pf q, fun x => ?_⟩
  show A x ↔ ∃ y a b, evalSigma M.mem (consEnv b (consEnv a (consEnv y (consEnv x (fun _ => op M pf q)))))
    (conjS (conj (fOp 4 1 0) (ren rG G)) (renS rS σ))
  simp only [ev_conjS M.mem hne, ev_conj, ev_fOp, ev_ren, ev_renS, envG, envS, cz, cs]
  constructor
  · intro hx
    exact ⟨f x, pf, q, ⟨rfl, (hG x (f x)).mpr rfl⟩, (hσ (f x)).mp ((hA x).mp hx)⟩
  · rintro ⟨y, a, b, ⟨hP, hg⟩, h⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hP
    have := (hG x y).mp hg
    subst this
    exact (hA x).mpr ((hσ _).mpr h)

theorem composeP {n : Nat} {U A : M.Carrier → Prop} (hU : IsPiDef M (n + 1) U)
    (hr : Delta0ManyOneReduces M A U) : IsPiDef M (n + 1) A := by
  obtain ⟨ψ, q, hψ⟩ := hU
  obtain ⟨f, G, pf, hG, hA⟩ := hr
  refine ⟨.all (.all (.all (implP (conj (fOp 4 1 0) (ren rG G)) (renP rS ψ)))), op M pf q, fun x => ?_⟩
  show A x ↔ ∀ y a b, evalPi M.mem (consEnv b (consEnv a (consEnv y (consEnv x (fun _ => op M pf q)))))
    (implP (conj (fOp 4 1 0) (ren rG G)) (renP rS ψ))
  simp only [ev_implP M.mem ⟨M.empty⟩, ev_conj, ev_fOp, ev_ren, ev_renP, envG, envS, cz, cs]
  constructor
  · rintro hx y a b ⟨hP, hg⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hP
    have := (hG x y).mp hg
    subst this
    exact (hψ _).mp ((hA x).mp hx)
  · intro h
    exact (hA x).mpr ((hψ _).mpr (h (f x) pf q ⟨rfl, (hG x (f x)).mpr rfl⟩))

theorem diagS (n : Nat) : ¬ IsPiDef M (n + 1) (sat M n).1 := by
  have hne : Nonempty M.Carrier := ⟨M.empty⟩
  rintro ⟨ψ, q, h⟩
  let θ : SigmaForm (n + 1) := .ex (conjS δd (renS rD (negP ψ)))
  let x0 := op M (codeSigma M θ) q
  have h1 := (corr n).1 θ _ _ (Rep_pairEnv x0 q)
  have h2 : evalSigma M.mem (consEnv x0 (fun _ => q)) θ ↔
      ∃ y, evalDelta0 M.mem (consEnv y (consEnv x0 (fun _ => q))) δd ∧
        evalSigma M.mem (fun k => consEnv y (consEnv x0 (fun _ => q)) (rD k)) (negP ψ) := by
    show (∃ y, evalSigma M.mem (consEnv y (consEnv x0 (fun _ => q))) (conjS δd (renS rD (negP ψ)))) ↔ _
    simp only [ev_conjS M.mem hne, ev_renS]
  rw [h2] at h1
  simp only [ev_δd, envD, ev_negP] at h1
  have h3 : (∃ y, (∃ a b, x0 = op M a b ∧ y = op M a (pairEnv M x0 b)) ∧
      ¬ evalPi M.mem (consEnv y (fun _ => q)) ψ) ↔
      ¬ evalPi M.mem (consEnv (op M (codeSigma M θ) (pairEnv M x0 q)) (fun _ => q)) ψ := by
    constructor
    · rintro ⟨y, ⟨a, b, hx, rfl⟩, hy⟩
      obtain ⟨rfl, rfl⟩ := op_inj M hx
      exact hy
    · intro hy; exact ⟨_, ⟨_, _, rfl, rfl⟩, hy⟩
  rw [h3, ← h] at h1
  exact (iff_not_self h1).elim

theorem diagP (n : Nat) : ¬ IsSigmaDef M (n + 1) (sat M n).2 := by
  rintro ⟨σ, q, h⟩
  let θ : PiForm (n + 1) := .all (implP δd (renP rD (negS σ)))
  let x0 := op M (codePi M θ) q
  have h1 := (corr n).2 θ _ _ (Rep_pairEnv x0 q)
  have h2 : evalPi M.mem (consEnv x0 (fun _ => q)) θ ↔
      ∀ y, evalDelta0 M.mem (consEnv y (consEnv x0 (fun _ => q))) δd →
        evalPi M.mem (fun k => consEnv y (consEnv x0 (fun _ => q)) (rD k)) (negS σ) := by
    show (∀ y, evalPi M.mem (consEnv y (consEnv x0 (fun _ => q))) (implP δd (renP rD (negS σ)))) ↔ _
    simp only [ev_implP M.mem ⟨M.empty⟩, ev_renP]
  rw [h2] at h1
  simp only [ev_δd, envD, ev_negS] at h1
  have h3 : (∀ y, (∃ a b, x0 = op M a b ∧ y = op M a (pairEnv M x0 b)) →
      ¬ evalSigma M.mem (consEnv y (fun _ => q)) σ) ↔
      ¬ evalSigma M.mem (consEnv (op M (codePi M θ) (pairEnv M x0 q)) (fun _ => q)) σ := by
    constructor
    · intro hy; exact hy _ ⟨_, _, rfl, rfl⟩
    · rintro hy y ⟨a, b, hx, rfl⟩
      obtain ⟨rfl, rfl⟩ := op_inj M hx
      exact hy
  rw [h3, ← h] at h1
  exact (iff_not_self h1).elim

theorem part2S (φ : Delta0Form) (x p : M.Carrier) :
    evalSigma M.mem (fun _ => op M (codeDelta0 M φ) (pairEnv M x p)) sat0S ↔
      evalDelta0 M.mem (consEnv x (fun _ => p)) φ := by
  rw [← d0S φ (Rep_pairEnv x p)]
  show (∃ T, evalDelta0 M.mem (consEnv T (fun _ => op M (codeDelta0 M φ) (pairEnv M x p))) _) ↔ _
  simp only [ev_exOp, ev_conj, ev_fValid, ev_bex, ev_eq, ev_mem, cz, cs]
  constructor
  · rintro ⟨T, c, E, hz, hT, q, hq, c', r, rfl, rfl, A, S, rfl, hA, hS⟩
    obtain ⟨rfl, rfl⟩ := op_inj M hz
    exact ⟨T, hT, A, S, hq, hA, hS⟩
  · rintro ⟨T, hT, A, S, hq, hA, hS⟩
    exact ⟨T, _, _, rfl, hT, _, hq, _, _, rfl, rfl, A, S, rfl, hA, hS⟩

theorem part2P (φ : Delta0Form) (x p : M.Carrier) :
    evalPi M.mem (fun _ => op M (codeDelta0 M φ) (pairEnv M x p)) sat0P ↔
      evalDelta0 M.mem (consEnv x (fun _ => p)) φ := by
  rw [← d0P φ (Rep_pairEnv x p)]
  show (∀ T, evalDelta0 M.mem (consEnv T (fun _ => op M (codeDelta0 M φ) (pairEnv M x p))) _) ↔ _
  simp only [ev_allOp, ev_imp, ev_fValid, ev_ball, ev_eq, ev_mem, cz, cs]
  constructor
  · intro h T hT A S hq hA
    exact h T _ _ rfl hT _ hq _ _ rfl rfl A S rfl hA
  · intro h T c E hz hT q hq c' r hqr hc A S hr hA
    subst hqr; subst hc; subst hr
    obtain ⟨rfl, rfl⟩ := op_inj M hz
    exact h T hT A S hq hA

theorem no_univ (U : M.Carrier → M.Carrier → Prop) : ¬ IsDelta0Universal M U := by
  rintro ⟨⟨φ, p, hφ⟩, hall⟩
  have hD : IsDelta0Def M (fun x => ¬ U x x) := by
    refine ⟨neg (ren rU φ), p, fun x => ?_⟩
    show ¬ U x x ↔ _
    rw [ev_neg, ev_ren, hφ]
    have : (fun k => consEnv x (fun _ => p) (rU k)) = consEnv x (consEnv x (fun _ => p)) := by
      funext k
      match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl
    rw [this]
  obtain ⟨c, hc⟩ := hall _ hD
  exact (iff_not_self (hc c).symm).elim

end
end OMA.mo_403024_proof

namespace OMA.mo_403024_proof
open OMA.S_mo_403024
open Classical

theorem U_eq (M : ZFModel) (n : Nat) :
    (fun z => evalSigma M.mem (fun _ => z) (lv n).s) = (sat M n).1 :=
  funext fun z => propext (ev_lv n (fun _ => z)).1

theorem UP_eq (M : ZFModel) (n : Nat) :
    (fun z => evalPi M.mem (fun _ => z) (lv n).p) = (sat M n).2 :=
  funext fun z => propext (ev_lv n (fun _ => z)).2

theorem solve : type_of% @OMA.S_mo_403024.main := by
  refine ⟨fun n => ⟨(lv n).s, (lv n).p, fun M => ?_⟩, ⟨sat0S, sat0P, fun M φ x p =>
    ⟨part2S φ x p, part2P φ x p⟩⟩, fun M n => ?_, fun M U => no_univ U, fun M U hU m => ?_⟩
  · show (∀ (φ : SigmaForm (n + 1)) (x p : M.Carrier),
        (fun z => evalSigma M.mem (fun _ => z) (lv n).s) (op M (codeSigma M φ) (pairEnv M x p)) ↔
          evalSigma M.mem (consEnv x (fun _ => p)) φ) ∧
      IsSigmaComplete M (n + 1) (fun z => evalSigma M.mem (fun _ => z) (lv n).s) ∧
      (∀ (ψ : PiForm (n + 1)) (x p : M.Carrier),
        (fun z => evalPi M.mem (fun _ => z) (lv n).p) (op M (codePi M ψ) (pairEnv M x p)) ↔
          evalPi M.mem (consEnv x (fun _ => p)) ψ) ∧
      IsPiComplete M (n + 1) (fun z => evalPi M.mem (fun _ => z) (lv n).p)
    rw [U_eq, UP_eq]
    exact ⟨fun φ x p => (corr n).1 φ _ _ (Rep_pairEnv x p), ⟨satS_def n, satS_red n⟩,
      fun ψ x p => (corr n).2 ψ _ _ (Rep_pairEnv x p), ⟨satP_def n, satP_red n⟩⟩
  · refine ⟨fun U hU hP => diagS n (composeP hP (hU.2 _ (satS_def n))),
      fun U hU hS => diagP n (composeS hS (hU.2 _ (satP_def n))),
      fun A ⟨φ, p, h⟩ => ⟨liftS φ, p, fun x => (h x).trans (ev_liftS M.mem φ _).symm⟩,
      fun A ⟨ψ, p, h⟩ => ⟨.ofPi ψ, p, fun x => (h x).trans (by simp only [evalSigma])⟩,
      ⟨(sat M n).1, satS_def n, diagS n⟩⟩
  · constructor
    · rintro ⟨σ, p, h⟩
      have hU1 : IsSigmaDef M (m + 1) U := ⟨liftS σ, p, fun x => (h x).trans (ev_liftS M.mem σ _).symm⟩
      have h2 : IsSigmaDef M (m + 1) (sat M (m + 1)).1 := composeS hU1 (hU (m + 1) _ (satS_def (m + 1)))
      obtain ⟨θ, q, hθ⟩ := h2
      exact diagS (m + 1) ⟨.ofSigma θ, q, fun x => (hθ x).trans (by simp only [evalPi])⟩
    · rintro ⟨ψ, p, h⟩
      have hU1 : IsPiDef M (m + 1) U := ⟨liftP ψ, p, fun x => (h x).trans (ev_liftP M.mem ψ _).symm⟩
      have h2 : IsPiDef M (m + 1) (sat M (m + 1)).1 := composeP hU1 (hU (m + 1) _ (satS_def (m + 1)))
      obtain ⟨θ, q, hθ⟩ := h2
      exact diagS (m + 1) ⟨liftP θ, q, fun x => (hθ x).trans (ev_liftP M.mem θ _).symm⟩

end OMA.mo_403024_proof

theorem OMA.solution : type_of% @OMA.S_mo_403024.main := OMA.mo_403024_proof.solve
