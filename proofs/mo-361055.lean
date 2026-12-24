import OMAStatements.S_mo_361055
import Mathlib

/-!
# A non-equicontinuous connected factor of a linear-complexity subshift

Write P = AB and Q = ABABB. Starting with two single symbols, replace
the towers A, B by P and P^k Q^k, with k = 1 + 10 |P| at each step.
The tower positions are numbered consecutively starting at zero.

* The tower paths are conjugate to a minimal binary subshift. Consecutive
  B's mark the Q blocks, so a whole run can be recognized at each level.
  At the appropriate scale a word meets at most one interface between
  periodic regions, giving the bound 60 n.
* Join positions by edges of step |A| modulo |A|+|B|. The bonding map
  projects each edge to an edge or a point, and collapses at least one
  edge of any two consecutive edges. Hence adjacency at every level
  defines a closed equivalence relation. The finite cycles are connected
  since the two heights stay coprime. A nonconstant continuous observable
  on the quotient and its translates give a connected metric factor.
* The two long runs exhibit returns at consecutive time differences
  because |P| and |Q| are coprime. Equicontinuity would make all times
  in each returning pair uniformly close on every orbit and hence force
  the action on the factor to be trivial.
-/

namespace Spin
/-- Positions 0,...,a-1 lie in the first tower, a,...,p-1 in the second. -/
structure Row where
  a : ℕ
  p : ℕ
  ha : 0 < a
  hp : a < p
  co : Nat.Coprime a p

namespace Row
variable (r : Row)

/-- In units of the old towers A and B, write P = AB and Q = ABABB.
The new towers are P and P^k Q^k. -/
def q := r.p + r.p + (r.p - r.a)
def k := 1 + r.p * 10
def c := r.p + r.k * r.p
def m := r.c + r.k * r.q

lemma pos : 1 < r.p := by have := r.ha; have := r.hp; omega
lemma qp : r.p + r.p < r.q := by unfold q; have := r.hp; omega
lemma kq : 3 * r.q < r.k := by unfold k q; have := r.pos; omega
lemma cp : r.p + r.p < r.c := by
  have := Nat.mul_le_mul_right r.p (show 2 ≤ r.k by have := r.kq; have := r.qp; omega)
  unfold c; have := r.pos; omega
lemma mc : r.c + r.q < r.m := by
  have := Nat.mul_le_mul_right r.q (show 2 ≤ r.k by have := r.kq; have := r.qp; omega)
  unfold m; have := r.qp; omega
lemma coq : Nat.Coprime r.p r.q := by
  rw [q, add_comm, ← mul_two, Nat.coprime_add_mul_left_right,
    Nat.coprime_self_sub_right r.hp.le]
  exact r.co.symm
lemma com : Nat.Coprime r.p r.m := by
  rw [m,c,add_comm,← add_assoc, Nat.coprime_add_mul_right_right, Nat.coprime_add_self_right]
  exact Nat.Coprime.mul_right (by simp [k, Nat.coprime_add_mul_left_right]) r.coq

def up : Row := ⟨r.p, r.m, by have := r.pos; omega,
  by have := r.mc; have := r.cp; omega, r.com⟩

def decode (s : ℕ) := if s < r.p then s else if s < r.p + r.p then s - r.p else s - (r.p + r.p) + r.a
def down (i : ℕ) := if i < r.c then i % r.p else r.decode ((i - r.c) % r.q)



lemma small (i : ℕ) : r.down i < r.p := by
  have := r.ha
  have := r.hp
  have h := Nat.mod_lt (i - r.c) (show 0 < r.q by have := r.qp; omega)
  unfold q at h
  unfold down decode q
  split
  · exact Nat.mod_lt _ (by omega)
  split_ifs <;> omega

lemma left {i : ℕ} (hi : i < r.p) : r.down i = i := by
  rw [down, if_pos (by have := r.cp; omega), Nat.mod_eq_of_lt hi]

lemma cm : r.c % r.p = 0 := by simp [c]

lemma last : r.down (r.m - 1) = r.p - 1 := by
  have := r.mc
  have := r.qp
  have := r.hp
  have := r.ha
  have he : (r.m - 1 - r.c) % r.q = r.q - 1 := by
    have e : r.m - 1 - r.c = r.q - 1 + (r.k - 1) * r.q := by
      have hk : r.k - 1 + 1 = r.k := by unfold k; omega
      have h := congrArg (· * r.q) hk
      rw [add_mul, one_mul] at h
      unfold m; omega
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [down, if_neg (by omega), he, decode]
  unfold q
  split_ifs <;> omega



def edge (i j : ℕ) := j = i + r.a ∨ j + (r.p - r.a) = i
def near (i j : ℕ) := i = j ∨ r.edge i j ∨ r.edge j i

lemma turn {i : ℕ} (hi : i < r.p) : r.edge i ((i + r.a) % r.p) := by
  have := r.hp
  unfold edge
  by_cases h : i + r.a < r.p
  · exact Or.inl (Nat.mod_eq_of_lt h)
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

lemma det {i j l : ℕ} (hi : i < r.p) (hj : j < r.p) (hl : l < r.p)
    (e : r.edge i j) (f : r.edge i l) : j = l := by
  have := r.hp; unfold edge at *; omega

lemma before {i : ℕ} (h : i < r.c) : r.down (i + r.p) = r.down i := by
  rw [down, down, if_pos h]
  split
  · exact Nat.add_mod_right _ _
  · have := r.qp
    rw [Nat.mod_eq_of_lt (show i + r.p - r.c < r.q by omega), decode, if_pos (by omega)]
    have e : (i + r.p - r.c) % r.p = i % r.p := by
      calc
        _ = (i + r.p - r.c + r.c) % r.p := by rw [Nat.add_mod, r.cm]; simp
        _ = _ := by rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right]
    rwa [Nat.mod_eq_of_lt (show i + r.p - r.c < r.p by omega)] at e

lemma wrapped {i : ℕ} (h : r.m ≤ i) (h' : i < r.m + r.p) :
    r.down (i - r.m) = r.down i := by
  have := r.mc; have := r.qp
  rw [r.left (by omega), down, if_neg (by omega),
    show i - r.c = i - r.m + r.k * r.q by unfold m at *; omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), decode, if_pos (by omega)]

lemma run {i : ℕ} (h : r.c ≤ i) :
    r.down (i + r.p) = r.decode (((i-r.c) % r.q + r.p) % r.q) := by
  rw [down, if_neg (by omega), show i+r.p-r.c = i-r.c+r.p by omega, Nat.mod_add_mod]

lemma turnQ {s : ℕ} (h : s < r.q) :
    r.decode ((s + r.p) % r.q) = r.decode s ∨
    (r.edge (r.decode s) (r.decode ((s+r.p)%r.q)) ∧
      r.p ≤ s ∧ s < r.p + r.p ∧
      ((s+r.p)%r.q < r.p ∨ r.p + r.p ≤ (s+r.p)%r.q)) := by
  have := r.ha; have := r.hp
  unfold q at *
  by_cases H : s + r.p < r.p + r.p + (r.p - r.a)
  · rw [Nat.mod_eq_of_lt H]
    unfold decode edge; split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold decode edge; split_ifs <;> omega

end Row
end Spin

namespace Spin.Row
variable (r : Row)
def live (i : ℕ) := r.c ≤ i ∧ r.p ≤ (i-r.c)%r.q ∧ (i-r.c)%r.q < r.p+r.p

lemma contract {i j : ℕ} (hi : i < r.m) (hj : j < r.m)
    (e : r.up.edge i j) :
    r.down i = r.down j ∨
    (r.edge (r.down i) (r.down j) ∧ r.live i ∧ ¬ r.live j) := by
  change j = i + r.p ∨ j + (r.m - r.p) = i at e
  have := r.qp; have := r.cp; have := r.mc
  have eq : r.down j = r.down (i+r.p) := by
    rcases e with e | e
    · rw [e]
    rw [show j = i+r.p-r.m by omega, r.wrapped (by omega) (by omega)]
  rw [eq]
  by_cases h : i < r.c
  · exact .inl (r.before h).symm
  have hs := Nat.mod_lt (i-r.c) (show 0 < r.q by omega)
  rw [r.run (by omega), down, if_neg h]
  rcases r.turnQ hs with h' | ⟨h',hl,hu,ho⟩
  · exact .inl h'.symm
  refine .inr ⟨h', ⟨by omega, hl, hu⟩, ?_⟩
  rintro ⟨hc,hl',hu'⟩
  rw [Nat.mod_add_mod, show i-r.c+r.p=j-r.c by omega] at ho
  omega

lemma projects {i j : ℕ} (hi : i < r.m) (hj : j < r.m)
    (e : r.up.near i j) : r.near (r.down i) (r.down j) := by
  rcases e with e|e|e
  · exact Or.inl (congrArg _ e)
  · rcases r.contract hi hj e with h|h
    · exact .inl h
    · exact .inr (.inl h.1)
  · rcases r.contract hj hi e with h|h
    · exact .inl h.symm
    · exact .inr (.inr h.1)

lemma two {i j l : ℕ} (hi : i < r.m) (hj : j < r.m) (hl : l < r.m)
    (e : r.up.near i j) (f : r.up.near j l) : r.near (r.down i) (r.down l) := by
  have u := r.projects hi hj e
  have v := r.projects hj hl f
  by_cases h : r.down i = r.down j
  · rwa [h]
  by_cases g : r.down j = r.down l
  · rwa [← g]
  have z := r.hp
  have := r.mc; have := r.cp
  rcases e with e|e|e <;> rcases f with f|f|f
  all_goals try subst i; contradiction
  all_goals try subst l; contradiction
  · exact False.elim (((r.contract hi hj e).resolve_left h).2.2
      ((r.contract hj hl f).resolve_left g).2.1)
  · left; congr 1; change j = i + r.p ∨ j + (r.m-r.p) = i at e
    change j = l + r.p ∨ j + (r.m-r.p) = l at f
    omega
  · left; rw [r.up.det hj hi hl e f]
  · exact False.elim (((r.contract hl hj f).resolve_left (Ne.symm g)).2.2
      ((r.contract hj hi e).resolve_left (Ne.symm h)).2.1)

def Next (i j : ℕ) :=
  if i+1 = r.a ∨ i+1 = r.p then j = 0 ∨ j = r.a else j = i+1

lemma down_start {j : ℕ} (hj : j = 0 ∨ j = r.p) : r.down j = 0 := by
  have := r.pos; have := r.cp
  rw [down, if_pos (by omega)]
  rcases hj with rfl|rfl <;> simp

lemma down_end {i : ℕ} (hi : i+1 = r.p ∨ i+1 = r.m) : r.down i = r.p-1 := by
  rcases hi with h|h
  · rw [r.left (by omega)]; omega
  rw [show i = r.m - 1 by omega, r.last]

lemma decode_next {s : ℕ} (h : s < r.q) :
    r.Next (r.decode s) (r.decode ((s+1)%r.q)) := by
  have := r.ha; have := r.hp
  by_cases e : s+1 = r.q
  · rw [e, Nat.mod_self]; unfold q at *
    unfold Next decode; split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (by omega : s+1 < r.q)]
  unfold q at *
  unfold Next decode; split_ifs <;> omega

lemma down_next {i j : ℕ} (hi : i < r.m) (e : r.up.Next i j) :
    r.Next (r.down i) (r.down j) := by
  have := r.pos; have := r.hp; have := r.ha
  change (if i+1 = r.p ∨ i+1 = r.m then j = 0 ∨ j = r.p else j = i+1) at e
  split at e
  next h =>
    rw [r.down_end h, r.down_start e, Next, if_pos (by omega)]
    exact Or.inl rfl
  subst j
  by_cases h : i < r.c
  · have eu : r.down (i+1) = (i+1)%r.p := by
      by_cases hh : i+1 < r.c
      · exact if_pos hh
      rw [show i+1=r.c by omega, down, if_neg (by omega), r.cm]
      simp [decode, show r.p ≠ 0 by omega]
    rw [eu, down, if_pos h, ← Nat.mod_add_mod, Next]
    have hm := Nat.mod_lt i (show 0 < r.p by omega)
    split
    · by_cases he : i%r.p+1 = r.p
      · simp [he]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [down, down, if_neg h, if_neg (by omega), show i+1-r.c=i-r.c+1 by omega,
    ← Nat.mod_add_mod]
  exact r.decode_next (Nat.mod_lt _ (by have := r.qp; omega))

end Spin.Row

namespace Spin
open Set Topology Filter
def row : ℕ → Row
  | 0 => ⟨1,2,by decide,by decide,by decide⟩
  | n+1 => (row n).up

def paths : Set (ℕ → ℕ) :=
  {x | ∀ n, x n < (row n).p ∧ (row n).down (x (n+1)) = x n}

abbrev X := ↥paths
instance : CompactSpace X := by
  rw [← isCompact_iff_compactSpace]
  apply (isCompact_pi_infinite (s := fun n => Iio (row n).p)
    (fun n => (finite_Iio _).isCompact)).of_isClosed_subset _ (fun x hx n => (hx n).1)
  unfold paths
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  rw [Set.ofPred_and]
  exact ((isClosed_discrete (Iio (row n).p)).preimage (continuous_apply (A := fun _ : ℕ => ℕ) n)).inter
    (isClosed_eq ((continuous_of_discreteTopology (f := (row n).down)).comp (continuous_apply (A := fun _ : ℕ => ℕ) (n+1))) (continuous_apply (A := fun _ : ℕ => ℕ) n))

def base : X := ⟨fun _ => 0, fun n => ⟨by exact Nat.zero_lt_of_lt (row n).pos,
  (row n).down_start (.inl rfl)⟩⟩
instance : Nonempty X := ⟨base⟩

def atN (n : ℕ) (x : X) := x.val n

lemma ct (n : ℕ) : Continuous (atN n) := (continuous_apply (A := fun _ : ℕ => ℕ) n).comp continuous_subtype_val
lemma bd (n : ℕ) (x : X) : atN n x < (row n).p := (x.property n).1
lemma link (n : ℕ) (x : X) : (row n).down (atN (n+1) x) = atN n x := (x.property n).2

lemma lower {x y : X} {i j : ℕ} (h : i ≤ j) (e : atN j x = atN j y) :
    atN i x = atN i y := by
  induction j, h using Nat.le_induction with
  | base => exact e
  | succ j _ ih => exact ih (by rw [← link j x, ← link j y, e])

def Rel (x y : X) := ∀ n, (row n).near (atN n x) (atN n y)

def glue : Setoid X where
  r := Rel
  iseqv := ⟨fun _ _ => Or.inl rfl,
    fun {_ _} h n => by specialize h n; unfold Row.near at *; tauto,
    fun {x y z} h g n => by
      rw [← link n x, ← link n z]
      exact (row n).two (bd (n+1) x) (bd (n+1) y) (bd (n+1) z) (h (n+1)) (g (n+1))⟩

lemma clrel : IsClosed {z : X × X | Rel z.1 z.2} := by
  unfold Rel
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  exact (isClosed_discrete {t : ℕ × ℕ | (row n).near t.1 t.2}).preimage
    (((ct n).comp continuous_fst).prodMk ((ct n).comp continuous_snd))

/-- The levels form a neighborhood basis. -/
lemma converges {x : X} {u : ℕ → X}
    (h : ∀ i, ∀ n ≥ i, atN i (u n) = atN i x) : Tendsto u atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono fun n hn => (h i n hn).symm)

end Spin

namespace Spin
namespace Row
variable (r : Row)
def inc (i : ℕ) := if i+1 = r.p then 0 else i+1
def dec (j : ℕ) := if j = 0 then r.p-1 else j-1

theorem inc_ok {i : ℕ} (hi : i < r.p) : r.Next i (r.inc i) ∧ r.inc i < r.p := by
  unfold Next inc; split_ifs <;> omega
theorem dec_ok {j : ℕ} (hj : j < r.p) : r.Next (r.dec j) j ∧ r.dec j < r.p := by
  have := r.ha
  unfold Next dec; split_ifs <;> omega

lemma casesN {i j : ℕ} (e : r.Next i j) :
    ((i+1 = r.a ∨ i+1 = r.p) ∧ (j=0 ∨ j=r.a)) ∨
    (¬ (i+1 = r.a ∨ i+1 = r.p) ∧ j=i+1) := by
  unfold Next at e; split at e <;> tauto

lemma after_down {i j : ℕ} (hi : i < r.m) (e : r.up.Next i j) :
    r.down (r.up.inc i) = r.down j := by
  have f := (r.up.inc_ok hi).1
  replace e := r.up.casesN e
  replace f := r.up.casesN f
  simp only [up] at e f
  unfold up
  by_cases h : i+1 = r.p ∨ i+1 = r.m
  · simp only [h, true_and, not_true, false_and, or_false] at f e
    rw [r.down_start f, r.down_start e]
  · simp only [h, false_and, not_false_eq_true, true_and, false_or] at f e
    rw [f,e]

lemma before_down {i j : ℕ} (hi : i < r.m) (hj : j < r.m) (e : r.up.Next i j) :
    r.down (r.up.dec j) = r.down i := by
  have f := (r.up.dec_ok hj).1
  replace e := r.up.casesN e
  replace f := r.up.casesN f
  simp only [up] at e f
  have b := (r.up.dec_ok hj).2
  change r.up.dec j < r.m at b
  have := r.cp; have := r.mc; have := r.pos
  by_cases h : j = 0 ∨ j = r.p
  · rw [r.down_end (i := r.up.dec j) (by unfold up dec at *; split_ifs at * <;> omega),
       r.down_end (by omega)]
  have he : i+1 = j := by omega
  rw [show r.up.dec j = i by unfold dec; split <;> omega]

lemma inc_edge {i j : ℕ} (hi : i < r.p) (hj : j < r.p) (e : r.edge i j) :
    r.edge (r.inc i) (r.inc j) := by
  have := r.hp; have := r.ha
  unfold edge at *
  unfold inc; split_ifs <;> omega
lemma dec_edge {i j : ℕ} (hi : i < r.p) (hj : j < r.p) (e : r.edge i j) :
    r.edge (r.dec i) (r.dec j) := by
  have := r.hp; have := r.ha
  unfold edge at *
  unfold dec; split_ifs <;> omega
end Row
open Row
def Move (x y : X) := ∀ n, (row n).Next (atN n x) (atN n y)
def step (x : X) : X :=
  ⟨fun n => (row n).down ((row (n+1)).inc (atN (n+1) x)), fun n =>
    ⟨(row n).small _, Eq.symm ((row n).after_down (bd (n+1) x) (by
      have h := (row (n+1)).down_next (bd (n+2) x) (((row (n+2)).inc_ok (bd (n+2) x)).1)
      rw [link] at h; exact h))⟩⟩

def back (x : X) : X :=
  ⟨fun n => (row n).down ((row (n+1)).dec (atN (n+1) x)), fun n =>
    ⟨(row n).small _, Eq.symm ((row n).before_down ((row (n+1)).small _) (bd (n+1) x) (by
      have h := (row (n+1)).down_next (((row (n+2)).dec_ok (bd (n+2) x)).2)
        (((row (n+2)).dec_ok (bd (n+2) x)).1)
      rw [link] at h; exact h))⟩⟩


lemma forward (x : X) : Move x (step x) := by
  intro n
  have h := (row n).down_next (bd (n+1) x) (((row (n+1)).inc_ok (bd (n+1) x)).1)
  rwa [link] at h

lemma backward (x : X) : Move (back x) x := by
  intro n
  have h := (row n).down_next (((row (n+1)).dec_ok (bd (n+1) x)).2)
    (((row (n+1)).dec_ok (bd (n+1) x)).1)
  rwa [link] at h

def T : X ≃ₜ X where
  toFun := step
  invFun := back
  left_inv x := by
    apply Subtype.ext; funext n
    exact ((row n).before_down (bd (n+1) x) (bd (n+1) _) (forward x (n+1))).trans (link n x)
  right_inv x := by
    apply Subtype.ext; funext n
    exact ((row n).after_down (bd (n+1) _) (backward x (n+1))).trans (link n x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n =>
      (continuous_of_discreteTopology (f := fun i => (row n).down ((row (n+1)).inc i))).comp
        (ct (n+1))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n =>
      (continuous_of_discreteTopology (f := fun i => (row n).down ((row (n+1)).dec i))).comp
        (ct (n+1))

lemma rel_step {x y : X} (h : Rel x y) : Rel (T x) (T y) := by
  intro n
  have hx := bd (n+1) x
  have hy := bd (n+1) y
  let r := row (n+1)
  apply (row n).projects (r.inc_ok hx).2 (r.inc_ok hy).2
  rcases h (n+1) with e|e|e
  · exact .inl (congrArg _ e)
  · exact .inr (.inl (r.inc_edge hx hy e))
  · exact .inr (.inr (r.inc_edge hy hx e))

lemma rel_back {x y : X} (h : Rel x y) : Rel (T.symm x) (T.symm y) := by
  intro n
  have hx := bd (n+1) x
  have hy := bd (n+1) y
  let r := row (n+1)
  apply (row n).projects (r.dec_ok hx).2 (r.dec_ok hy).2
  rcases h (n+1) with e|e|e
  · exact .inl (congrArg _ e)
  · exact .inr (.inl (r.dec_edge hx hy e))
  · exact .inr (.inr (r.dec_edge hy hx e))

end Spin

namespace Spin
open Set Filter Topology
def go (i : ℤ) := (T.toEquiv : Equiv.Perm X) ^ i
@[simp] lemma go_zero (x : X) : go 0 x = x := by simp [go]
lemma go_add (i j : ℤ) (x : X) : go (i+j) x = go i (go j x) := by
  simp only [go, zpow_add, Equiv.Perm.mul_apply]

lemma go_one (x : X) : go 1 x = T x := by simp [go]
lemma go_neg (x : X) : go (-1) x = T.symm x := by
  unfold go; rw [zpow_neg_one]; rfl

lemma advances (n : ℕ) (x : X) (i : ℤ) :
    (row n).Next (atN n (go i x)) (atN n (go (i+1) x)) := by
  rw [add_comm, go_add, go_one]; exact forward _ n

lemma ctgo (i : ℤ) : Continuous (go i) := by
  induction i using Int.induction_on with
  | zero => simpa only [show ⇑(go 0) = id from funext go_zero] using (continuous_id : Continuous (id : X → X))
  | succ i ih =>
    rw [show ⇑(go (↑i+1)) = T ∘ go i from funext fun x => by
      rw [add_comm, go_add, go_one]; rfl]
    exact T.continuous.comp ih
  | pred i ih =>
    rw [show ⇑(go (-↑i-1)) = T.symm ∘ go (-↑i) from funext fun x => by
      rw [sub_eq_add_neg, add_comm, go_add, go_neg]; rfl]
    exact T.symm.continuous.comp ih

lemma grel {x y : X} (h : Rel x y) (i : ℤ) : Rel (go i x) (go i y) := by
  induction i using Int.induction_on with
  | zero => simpa
  | succ i ih => rw [add_comm, go_add, go_add, go_one, go_one]; exact rel_step ih
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, go_add, go_add, go_neg, go_neg]; exact rel_back ih

lemma travel (n : ℕ) (x : X) (i d : ℕ) (h : atN n x = i)
    (b : i+d < (row n).a ∨ (row n).a ≤ i ∧ i+d < (row n).p) :
    atN n (go d x) = i+d := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have e := (row n).casesN (advances n x ↑d)
    rw [ih (by omega)] at e
    rw [Nat.cast_succ]; have := (row n).hp; omega

lemma return_start (n : ℕ) (x : X) :
    ∃ t : ℤ, atN n (go t x) = 0 ∨ atN n (go t x) = (row n).a := by
  suffices ∀ d : ℕ, ∀ t : ℤ, atN n (go t x) ≤ d →
      ∃ s : ℤ, atN n (go s x) = 0 ∨ atN n (go s x) = (row n).a from
    this _ 0 le_rfl
  intro d
  induction d with
  | zero => exact fun t h => ⟨t, .inl (by omega)⟩
  | succ d ih =>
    intro t ht
    have e := (row n).casesN (advances n x (t-1))
    rw [sub_add_cancel] at e
    rcases e with e|e
    · exact ⟨t,e.2⟩
    exact ih (t-1) (by omega)

lemma visits (n : ℕ) (x : X) (j : ℕ) (hj : j < (row n).p) :
    ∃ t : ℤ, atN n (go t x) = j := by
  obtain ⟨t,h⟩ := return_start (n+1) x
  let r := row n
  change _ ∨ _ = r.p at h
  change j < r.p at hj
  have hc := r.cp; have hm := r.mc
  refine ⟨↑j + t, ?_⟩
  rw [go_add, ← link]
  rcases h with h | h
  · rw [travel (n+1) _ 0 j h (.inl (by simpa)), zero_add, r.left hj]
  · have hb : (row (n+1)).a ≤ r.p ∧ r.p+j < (row (n+1)).p := by
      change r.p ≤ r.p ∧ r.p+j < r.m; omega
    rw [travel (n+1) _ r.p j h (.inr hb)]
    change r.down _ = _
    rw [Row.down, if_pos (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hj]

lemma dense_go (x : X) : DenseRange (fun t => go t x) := by
  intro y
  choose t ht using fun n => visits n x _ (bd n y)
  exact mem_closure_of_tendsto (converges (u := fun n => go (t n) x)
    (fun _ n h => lower h (ht n))) (.of_forall fun n => ⟨t n,rfl⟩)

end Spin

namespace Spin
open Set
abbrev Q := Quotient glue
def proj := Quotient.mk glue
lemma psur : Function.Surjective proj := Quotient.mk_surjective
lemma pct : Continuous proj := continuous_quotient_mk'
lemma peq {x y : X} : proj x = proj y ↔ Rel x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma pc : IsClosedMap proj := by
  intro F hF
  apply (isClosed_coinduced (f := proj)).mpr
  have he : proj ⁻¹' (proj '' F) = Prod.snd '' ({z : X × X | Rel z.1 z.2} ∩ Prod.fst ⁻¹' F) := by
    ext x; constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨(y,x),⟨peq.mp e,hy⟩,rfl⟩
    · rintro ⟨⟨y,z⟩,⟨h,hy⟩,rfl⟩
      exact ⟨y,hy,peq.mpr h⟩
  rw [he]
  exact ((clrel.inter (hF.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

lemma normQ : NormalSpace Q := by
  constructor
  intro s t hs ht hd
  obtain ⟨u,v,hu,hv,su,tv,h⟩ := normal_separation (hs.preimage pct) (ht.preimage pct)
    (Disjoint.preimage proj hd)
  refine ⟨(proj '' uᶜ)ᶜ, (proj '' vᶜ)ᶜ, (pc _ hu.isClosed_compl).isOpen_compl,
    (pc _ hv.isClosed_compl).isOpen_compl, ?_, ?_, disjoint_left.mpr ?_⟩
  · rintro _ hx ⟨x,hx',rfl⟩; exact hx' (su hx)
  · rintro _ hx ⟨x,hx',rfl⟩; exact hx' (tv hx)
  · intro y hy hz
    obtain ⟨x,rfl⟩ := psur y
    exact disjoint_left.mp h (show x ∈ u from Classical.byContradiction fun a => hy ⟨x,a,rfl⟩)
      (Classical.byContradiction fun a => hz ⟨x,a,rfl⟩)

theorem obs : ∃ f : X → ℝ, Continuous f ∧ (∀ x y, Rel x y → f x = f y) ∧
    ∃ x y, f x ≠ f y := by
  let : NormalSpace Q := normQ
  let y := go 1 base
  have ne : proj base ≠ proj y := by
    intro h
    have d := peq.mp h 1
    have e : atN 1 y = 1 := travel 1 base 0 1 rfl (by decide)
    rw [e, show atN 1 base = 0 by rfl] at d
    revert d
    unfold Row.near Row.edge
    decide
  obtain ⟨g,hg,hg',_⟩ := exists_continuous_zero_one_of_isClosed
    (pc _ (isClosed_singleton (x := base))) (pc _ (isClosed_singleton (x := y)))
    (by simpa using ne)
  refine ⟨g ∘ proj, g.continuous.comp pct, fun x y h => congrArg g (peq.mpr h), base, y, ?_⟩
  have h0 : g (proj base) = 0 := hg (mem_image_of_mem _ (mem_singleton _))
  have h1 : g (proj y) = 1 := hg' (mem_image_of_mem _ (mem_singleton _))
  simp [h0,h1]

lemma cross {s : Set X} (hs : s.Nonempty) (ht : sᶜ.Nonempty) (n : ℕ) :
    ∃ x ∈ s, ∃ y ∈ sᶜ, (row n).near (atN n x) (atN n y) := by
  by_contra! h
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  let r := row n
  have stay (a b : X) (ha : a ∈ s) (e : r.near (atN n a) (atN n b)) : b ∈ s :=
    Classical.byContradiction fun hb => h a ha b hb e
  have bp (z : X) (hz : z ∈ s) (j : ℕ) :
      ∃ w ∈ s, atN n w = (atN n z + r.a*j) % r.p := by
    induction j with
    | zero => exact ⟨z,hz,by simp [Nat.mod_eq_of_lt (bd n z),r]⟩
    | succ j ih =>
      obtain ⟨a,ha,ea⟩ := ih
      obtain ⟨t,et⟩ := visits n base _ (Nat.mod_lt (atN n a + r.a) (show 0 < r.p by have := r.pos; omega))
      refine ⟨go t base, stay a _ ha (.inr (.inl (by rw [et]; exact r.turn (bd n a)))), ?_⟩
      rw [et,ea,Nat.mod_add_mod,Nat.mul_succ,add_assoc]
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime r.co r.pos
  have adv (z : X) (hz : z ∈ s) (d : ℕ) :
      ∃ w ∈ s, atN n w = (atN n z + d) % r.p := by
    obtain ⟨w,hw,e⟩ := bp z hz (u*d)
    refine ⟨w,hw,?_⟩
    rw [e, ← mul_assoc, Nat.add_mod, Nat.mul_mod, hu, one_mul, Nat.mod_mod, ← Nat.add_mod]
  obtain ⟨w,hw,ew⟩ := adv x hx (r.p-atN n x)
  rw [Nat.add_sub_of_le (bd n x).le, Nat.mod_self] at ew
  obtain ⟨b,hb,eb⟩ := adv w hw (atN n y)
  rw [ew,zero_add,Nat.mod_eq_of_lt (bd n y)] at eb
  exact hy (stay b y hb (.inl eb))



theorem connected_factor {Y : Type} [TopologicalSpace Y] (f : X → Y) (hf : Continuous f)
    (sur : Function.Surjective f) (hr : ∀ x y, Rel x y → f x = f y) :
    ConnectedSpace Y := by
  let : Nonempty Y := ⟨f base⟩
  suffices PreconnectedSpace Y from { toPreconnectedSpace := this, toNonempty := ⟨f base⟩ }
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  by_contra! h
  let v := f ⁻¹' s
  have hv : IsClopen v := hs.preimage hf
  have hv1 : v.Nonempty := h.1.preimage sur
  have hv2 : vᶜ.Nonempty := (nonempty_compl.mpr h.2).preimage sur
  let R (n : ℕ) : Set (X × X) :=
    (v ×ˢ vᶜ) ∩ {z | (row n).near (atN n z.1) (atN n z.2)}
  have hc (n : ℕ) : IsClosed (R n) :=
    (hv.isClosed.prod hv.isOpen.isClosed_compl).inter
      ((isClosed_discrete {t : ℕ × ℕ | (row n).near t.1 t.2}).preimage
      (((ct n).comp continuous_fst).prodMk ((ct n).comp continuous_snd)))
  have ht (n : ℕ) : R (n+1) ⊆ R n := by
    rintro ⟨x,y⟩ ⟨hxy,e⟩
    refine ⟨hxy, ?_⟩
    exact show (row n).near (atN n x) (atN n y) from by
      rw [← link n x, ← link n y]; exact (row n).projects (bd (n+1) x) (bd (n+1) y) e
  have hp (n : ℕ) : (R n).Nonempty := by
    obtain ⟨a,ha,b,hb,e⟩ := cross hv1 hv2 n
    exact ⟨(a,b),⟨ha,hb⟩,e⟩
  obtain ⟨⟨a,b⟩,e⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    R ht hp (hc 0).isCompact hc
  replace e := mem_iInter.mp e
  have eq := hr a b fun n => (e n).2
  exact (e 0).1.2 (show f b ∈ s from eq ▸ (show f a ∈ s from (e 0).1.1))
end Spin

namespace Spin
namespace Row
variable (r : Row)
def mark (i : ℕ) := r.c ≤ i ∧ (i-r.c)%r.q + 1 = r.p+r.p
def first := r.c + (r.p+r.p-1)

lemma big : r.p + r.q < r.c := by
  have := Nat.mul_le_mul_right r.k (show 1 ≤ r.p by have := r.pos; omega)
  rw [one_mul,mul_comm] at this
  have := r.kq; unfold c; omega

lemma markD {i : ℕ} (hi : i < r.m) :
    r.mark i ↔ r.down i = r.p-1 ∧ r.down (i+1) = r.a := by
  have := r.pos; have := r.ha; have := r.hp
  by_cases h : i < r.c
  · have hm : r.down (i+1) = (i+1)%r.p := by
      by_cases hh : i+1 < r.c
      · exact if_pos hh
      rw [show i+1=r.c by omega, down, if_neg (by omega), r.cm]
      simp [decode, show r.p ≠ 0 by omega]
    rw [hm,down,if_pos h,← Nat.mod_add_mod]
    unfold mark
    constructor
    · rintro ⟨hl,_⟩; omega
    · rintro ⟨he,hj⟩
      rw [show i%r.p+1 = r.p by omega,Nat.mod_self] at hj
      omega
  have hs := Nat.mod_lt (i-r.c) (show 0 < r.q by have := r.qp; omega)
  rw [down, down, if_neg h, if_neg (by omega), show i+1-r.c=i-r.c+1 by omega, ← Nat.mod_add_mod]
  unfold mark
  generalize he : (i-r.c)%r.q = s at *
  by_cases hh : s+1 = r.q
  · rw [hh,Nat.mod_self]; unfold q at *
    unfold decode; split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (by omega : s+1 < r.q)]
  unfold q at *
  unfold decode; split_ifs <;> omega

lemma mark_step {i j : ℕ} (hi : i < r.m) (e : r.up.Next i j) :
    r.mark i ↔ r.down i = r.p-1 ∧ r.down j = r.a := by
  rw [r.markD hi]
  have h := r.up.casesN e
  change ((_ = r.p ∨ _ = r.m) ∧ (j=0 ∨ j=r.p)) ∨ _ at h
  rcases h with ⟨h,hj⟩|⟨_,rfl⟩
  · rw [r.down_start hj]
    have := r.ha; have := r.pos
    rcases h with h | h
    · rw [h, r.down_start (.inr rfl)]
    rw [h, ← r.wrapped (i:=r.m) le_rfl (by omega),Nat.sub_self,r.down_start (.inl rfl)]
  · rfl

lemma first_ok : r.mark r.first ∧ r.p + r.q ≤ r.first ∧ r.first < r.m ∧
    ¬ r.mark (r.first - r.q) := by
  have := r.qp; have := r.big; have := r.mc; have := r.pos
  unfold first mark
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma later {i : ℕ} (hi : r.mark i) (h : i ≠ r.first) :
    r.p + r.q ≤ i ∧ r.mark (i-r.q) := by
  obtain ⟨hc,he⟩ := hi
  unfold first at h
  have := r.big; have := r.pos
  have he' : r.q ≤ i-r.c := by
    by_contra! h'
    rw [Nat.mod_eq_of_lt h'] at he; omega
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.sub_right_comm]
  rwa [Nat.mod_eq_sub_mod he'] at he
end Row

lemma walk (n : ℕ) (x : X) (i j : ℕ) (h : atN n x = i)
    (b : (row n).a ≤ i ∧ (row n).a ≤ j ∧ j < (row n).p) :
    atN n (go ((j : ℤ)-i) x) = j := by
  have backtrack (d : ℕ) (hd : (row n).a+d ≤ i) :
      atN n (go (-↑d) x) = i-d := by
    induction d with
    | zero => simpa using h
    | succ d ih =>
      have e := (row n).casesN (advances n x (-↑(d+1 : ℕ)))
      rw [show -↑(d+1 : ℕ) + (1:ℤ) = -↑d by omega, ih (by omega)] at e
      have := (row n).ha
      omega
  by_cases u : i ≤ j
  · rw [show (j:ℤ)-i = ↑(j-i : ℕ) by omega, travel n x i _ h (.inr (by omega))]
    omega
  rw [show (j:ℤ)-i = -↑(i-j : ℕ) by omega, backtrack _ (by omega)]
  omega


lemma mark_read (n : ℕ) (x : X) :
    (row n).mark (atN (n+1) x) ↔
    atN n x = (row n).p - 1 ∧ atN n (T x) = (row n).a := by
  rw [← link n x, ← link n (T x)]
  exact (row n).mark_step (bd (n+1) x) (forward x (n+1))

lemma see_first (n : ℕ) (x : X) :
    atN (n+1) x = (row n).first ↔ (row n).mark (atN (n+1) x) ∧
      ¬ (row n).mark (atN (n+1) (go (-↑(row n).q) x)) := by
  let r := row n
  have B (h : r.p + r.q ≤ atN (n+1) x) :
      atN (n+1) (go (-↑r.q) x) = atN (n+1) x - r.q := by
    have hm : atN (n+1) x < r.m := bd (n+1) x
    convert walk (n+1) x _ (atN (n+1) x-r.q) rfl (by
      change r.p ≤ _ ∧ r.p ≤ _ ∧ _ < r.m
      omega) using 3
    congr 1; omega
  obtain ⟨hm,hp,_,hd⟩ := r.first_ok
  change _ = r.first ↔ r.mark _ ∧ ¬ r.mark (atN (n+1) (go (-↑r.q) x))
  constructor
  · intro e; rw [B (e.symm ▸ hp), e]; exact ⟨hm,hd⟩
  rintro ⟨h,h'⟩
  by_contra hf
  obtain ⟨hp',hm'⟩ := r.later h hf
  rw [B hp'] at h'; contradiction

lemma lift_track (n : ℕ) (x y : X)
    (e : ∀ t : ℤ, atN n (go t x) = atN n (go t y)) :
    atN (n+1) x = atN (n+1) y := by
  let r := row n
  have ma (i : ℤ) : r.mark (atN (n+1) (go i x)) ↔ r.mark (atN (n+1) (go i y)) := by
    rw [mark_read, mark_read, ← go_one, ← go_one, ← go_add, ← go_add, e, e]
  have fa (i : ℤ) : atN (n+1) (go i x) = r.first ↔ atN (n+1) (go i y) = r.first := by
    rw [see_first, see_first, ← go_add, ← go_add, ma, ma]
  have recover (a b : X) (h : r.p ≤ atN (n+1) a)
      (g : ∀ i, atN (n+1) (go i a) = r.first ↔ atN (n+1) (go i b) = r.first) :
      atN (n+1) b = atN (n+1) a := by
    have hp := r.first_ok.2.1
    have hm := r.first_ok.2.2.1
    have hx : atN (n+1) a < r.m := bd (n+1) a
    have hw := walk (n+1) a _ r.first rfl (by
      change r.p ≤ _ ∧ r.p ≤ _ ∧ _ < r.m; omega)
    have hw' := walk (n+1) _ r.first (atN (n+1) a) ((g _).mp hw) (by
      change r.p ≤ _ ∧ r.p ≤ _ ∧ _ < r.m; omega)
    rwa [← go_add, show (atN (n+1) a : ℤ)-r.first+(r.first-atN (n+1) a)=0 by omega, go_zero] at hw'
  by_cases hx : r.p ≤ atN (n+1) x
  · exact (recover x y hx fa).symm
  by_cases hy : r.p ≤ atN (n+1) y
  · exact recover y x hy (fun i => (fa i).symm)
  specialize e 0
  rw [go_zero,go_zero,← link n x,← link n y, (row n).left (lt_of_not_ge hx),
    (row n).left (lt_of_not_ge hy)] at e
  exact e

end Spin

namespace Spin
open Set Topology OMA.S_mo_361055
def code (x : X) (i : ℤ) : Fin 2 := ⟨atN 0 (go i x), bd 0 _⟩
lemma code_ct : Continuous code := by
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := fun x : ℕ => (⟨x%2,Nat.mod_lt _ (by decide)⟩ : Fin 2))).comp
    ((ct 0).comp (ctgo i)) |>.congr fun x => Fin.ext (Nat.mod_eq_of_lt (bd 0 _))

lemma code_inj : Function.Injective code := by
  intro x y he
  have hall (n : ℕ) (i : ℤ) : atN n (go i x) = atN n (go i y) := by
    induction n generalizing i with
    | zero => exact congrArg Fin.val (congrFun he i)
    | succ n ih =>
      apply lift_track
      intro t; rw [← go_add,← go_add]; exact ih _
  exact Subtype.ext (funext fun n => by simpa [atN] using hall n 0)

noncomputable def symb : X ≃ₜ range code :=
  (code_ct.isClosedEmbedding code_inj).isEmbedding.toHomeomorph

lemma symb_eq (x : X) : (symb x).val = code x := rfl
lemma code_shift (x : X) : shift 2 (code x) = code (T x) := by
  funext i; simp only [shift,Equiv.coe_fn_mk,code,go_add,go_one]

lemma lift_iter {Y : Type} (S : Equiv.Perm Y) (f : X → Y) (h : ∀ x, S (f x) = f (T x))
    (x : X) (i : ℤ) : (S ^ i) (f x) = f (go i x) := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, h, go_add, go_one]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
      go_add, go_neg]
    apply S.injective; rw [h,T.apply_symm_apply]
    exact S.apply_symm_apply _

lemma minimal : IsMinimalSubshift 2 (range code) := by
  refine ⟨⟨code base,base,rfl⟩, (isCompact_range code_ct).isClosed, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨T x,(code_shift x).symm⟩,⟨T.symm x,by
      apply (shift 2).injective; rw [code_shift,T.apply_symm_apply,Equiv.apply_symm_apply]⟩⟩
  rintro _ ⟨x,rfl⟩
  simp_rw [lift_iter (shift 2) code code_shift]
  apply le_antisymm (closure_minimal (by rintro _ ⟨t,rfl⟩; exact ⟨_,rfl⟩)
    (isCompact_range code_ct).isClosed)
  rintro _ ⟨y,rfl⟩
  choose t ht using fun n => visits n x _ (bd n y)
  exact mem_closure_of_tendsto ((code_ct.tendsto y).comp
    (converges (u := fun n => go (t n) x) (fun _ n h => lower h (ht n))))
    (.of_forall fun n => ⟨t n,rfl⟩)
end Spin

namespace Spin
namespace Row
variable (r : Row)
def out (i : ℕ) := if i < r.m then r.down i else (i-r.m)%r.p

lemma out_bound : r.m ≤ 5*(r.k*r.p) := by
  have ha := Nat.mul_le_mul_left r.k (show r.q ≤ 3*r.p by unfold q; omega)
  rw [← mul_assoc, mul_comm r.k 3,mul_assoc] at ha
  have hb := r.cp
  unfold m c at *
  omega

lemma span : r.c + r.k*r.p ≤ r.m := by
  unfold m; have := r.qp; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

lemma wrap_out {d : ℕ} (h : d < r.k*r.p) {j : ℕ} (hj : j = 0 ∨ j = r.p) :
    r.out (r.m+d) = r.out (j+d) ∧ r.out (r.p+d) = r.out (j+d) := by
  have hc : r.p + d < r.c := by unfold c; omega
  have := r.mc; have := r.cp
  have f (i : ℕ) (g : i < r.c) : r.out i = i % r.p := by
    rw [out,if_pos (by omega),down,if_pos g]
  rw [f (j+d) (by omega), f (r.p+d) hc, out, if_neg (by omega),
    Nat.add_sub_cancel_left, Nat.add_mod_left]
  rcases hj with rfl|rfl <;> simp

/-- At a given scale there are only two periodic interiors and two interfaces. -/
def pattern (d : Fin 4) (s t : ℕ) :=
  if d = 0 then (s+t)%r.p
  else if d = 1 then r.decode ((s+t)%r.q)
  else if d = 2 then r.out (r.c-s+t)
  else r.out (r.m-s+t)

lemma cover (l : ℕ) (h : r.p ≤ 5*l) (hl : 1 ≤ l) (i : ℕ) (hi : i < r.m) :
    ∃ z : Fin 4 × Fin (15*l), ∀ t < l, r.out (i+t) = r.pattern z.1 z.2 t := by
  have := r.mc; have := r.qp; have := r.pos
  by_cases a : i < r.c
  · by_cases b : i+l ≤ r.c
    · refine ⟨(0,⟨i%r.p,lt_of_lt_of_le (Nat.mod_lt i (by omega)) (by omega)⟩), fun t ht => ?_⟩
      simp only [pattern, if_true, Nat.mod_add_mod]
      rw [out,if_pos (by omega),down,if_pos (by omega)]
    refine ⟨(2,⟨r.c-i,by omega⟩),fun t ht => ?_⟩
    simp [pattern,Nat.sub_sub_self a.le]
  by_cases b : i+l ≤ r.m
  · have hq : r.q ≤ 15*l := by unfold q; omega
    refine ⟨(1,⟨(i-r.c)%r.q,lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hq⟩),fun t ht => ?_⟩
    rw [out, if_pos (by omega),down, if_neg (by omega),show i+t-r.c=i-r.c+t by omega]
    simp [pattern,Nat.mod_add_mod]
  refine ⟨(3,⟨r.m-i,by omega⟩),fun t ht => ?_⟩
  simp [pattern,Nat.sub_sub_self hi.le]
end Row

lemma scale (l : ℕ) (hl : 1 ≤ l) : ∃ n, (row n).p ≤ 5*l ∧ l ≤ (row n).k*(row n).p := by
  have ex (n : ℕ) : n < (row n).p := by
    induction n with
    | zero => decide
    | succ n ih =>
      change n+1 < (row n).m
      have := (row n).mc; have := (row n).cp; omega
  have hex : ∃ n, l ≤ (row n).k*(row n).p := by
    refine ⟨l,?_⟩
    have := (row l).cp
    unfold Row.c at this
    have := ex l; omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => change 2 ≤ _; omega
  | succ n =>
    have := Nat.find_min hex (m:=n) (by omega)
    exact le_trans (row n).out_bound (by omega)

lemma window (n : ℕ) (x : X) (t : ℕ) (h : t < (row n).k*(row n).p) :
    atN n (go t x) = (row n).out (atN (n+1) x + t) := by
  let r := row n
  induction t generalizing x with
  | zero =>
    rw [Nat.cast_zero,go_zero,add_zero,Row.out,if_pos (show atN (n+1) x < (row n).m from bd (n+1) x),link]
  | succ t ih =>
    rw [Nat.cast_succ,go_add,go_one,ih _ (by omega)]
    have hn := (row (n+1)).casesN (forward x (n+1))
    change (atN (n+1) x + 1 = r.p ∨ atN (n+1) x + 1 = r.m) ∧
      (atN (n+1) (T x) = 0 ∨ atN (n+1) (T x) = r.p) ∨ _ at hn
    rw [show atN (n+1) x + t.succ = atN (n+1) x + 1 + t by omega]
    rcases hn with ⟨e,g⟩|⟨_,e⟩
    · have he := r.wrap_out (d:=t) (by change t+1 < r.k*r.p at h; omega) g
      rcases e with e|e
      · rw [e]; exact he.2.symm
      · rw [e]; exact he.1.symm
    exact congrArg (fun i => (row n).out (i+t)) e


open Set OMA.S_mo_361055
theorem linear : LinearComplexity 2 (range code) := by
  classical
  refine ⟨60,fun l hl => ?_⟩
  obtain ⟨n,hp,hn⟩ := scale l hl
  let pick (i : ℕ) : X := if h : ∃ x : X, atN n x = i then h.choose else base
  have pick_eq (x : X) : atN n (pick (atN n x)) = atN n x := by
    have e : ∃ y : X, atN n y = atN n x := ⟨x,rfl⟩
    simp only [pick,dif_pos e,e.choose_spec]
  let gen (z : Fin 4 × Fin (15*l)) (t : Fin l) : Fin 2 :=
    ⟨atN 0 (pick ((row n).pattern z.1 z.2 t)),bd 0 _⟩
  have sub : words 2 (range code) l ⊆ gen '' univ := by
    rintro w ⟨_,⟨x,rfl⟩,i,hw⟩
    obtain ⟨z,hz⟩ := (row n).cover l hp hl _ (bd (n+1) (go i x))
    refine ⟨z,mem_univ _,?_⟩
    funext t
    rw [← hw t]
    apply Fin.ext
    apply lower (Nat.zero_le n)
    change atN n (pick ((row n).pattern z.1 z.2 t)) = atN n (go (i + t.val) x)
    rw [add_comm,go_add,← hz t t.isLt, ← window n (go i x) t (lt_of_lt_of_le t.isLt hn),
      pick_eq]
  refine (ncard_le_ncard sub).trans ((ncard_image_le (s:=univ) (f:=gen)).trans ?_)
  simp [ncard_univ,Nat.card_eq_fintype_card,← mul_assoc]

end Spin

namespace Spin
open Set Topology Filter
/-- Each row contains whole runs of two different periods, so long that
two returns to level zero can be chosen at consecutive time differences. -/
lemma returns (n : ℕ) :
    ∃ (d : ℕ) (x y : X), atN n x = 0 ∧ atN n (go (↑d+1) x) = 0 ∧
      atN n y = 0 ∧ atN n (go d y) = 0 := by
  let r := row n
  have hp := r.pos
  have hq := r.qp
  have hk := r.kq
  have hc := r.cp
  have hm := r.mc
  obtain ⟨i,hi,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime r.coq (by omega)
  let d := r.q * (r.p*i/r.q)
  have he' : d+1 = r.p*i := by
    have := Nat.div_add_mod (r.p*i) r.q
    rw [he] at this; exact this
  have h1 : r.p + (d+1) < r.c := by
    have h := Nat.mul_lt_mul_of_pos_left (show i < r.k by omega) (show 0 < r.p by omega)
    rw [he',Row.c,mul_comm r.k r.p]; omega
  have h2 : r.c + d < r.m := by
    have h := r.span
    unfold Row.c at h1; omega
  obtain ⟨t,ht⟩ := visits (n+1) base r.p (show r.p < r.m by omega)
  obtain ⟨u,hu⟩ := visits (n+1) base r.c (show r.c < r.m by omega)
  refine ⟨d,go t base,go u base,?_,?_,?_,?_⟩
  · rw [← link n,ht]; exact r.down_start (.inr rfl)
  · rw [← link n,← Nat.cast_succ, travel (n+1) _ r.p _ ht (.inr ⟨le_rfl,show r.p + (d+1) < r.m by omega⟩)]
    change r.down _ = _
    rw [Row.down,if_pos h1, Nat.add_mod_left,he', Nat.mul_mod_right]
  · rw [← link n,hu]; change r.down _ = _
    rw [Row.down, if_neg (by omega), Nat.sub_self, Nat.zero_mod, Row.decode, if_pos (by omega)]
  · rw [← link n,travel (n+1) _ r.c _ hu (.inr ⟨show r.p ≤ r.c by omega,h2⟩)]
    change r.down _ = _
    rw [Row.down, if_neg (by omega), Nat.add_sub_cancel_left, show d%r.q = 0 by
      exact Nat.mul_mod_right _ _, Row.decode, if_pos (by omega)]

lemma near_base {Y : Type} [MetricSpace Y] (f : X → Y) (hf : Continuous f)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ n, ∀ x, atN n x = 0 → dist (f x) (f base) < δ := by
  by_contra! h
  choose x hx hd' using h
  have ht := (hf.tendsto base).comp (converges (u := x) (x := base)
    (fun _ n hn => lower hn (hx n)))
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht δ hd).exists
  exact (not_lt.mpr (hd' n)) hn

theorem obstruction {Y : Type} [MetricSpace Y] (S : Y ≃ₜ Y) (f : X → Y)
    (hf : Continuous f) (hS : ∀ x, S (f x) = f (T x))
    (eq : Equicontinuous (fun i : ℤ => ⇑((S.toEquiv : Equiv.Perm Y) ^ i))) (z : X) :
    f z = f (T z) := by
  by_contra h
  let ε := dist (f z) (f (T z)) / 5
  have he : 0 < ε := div_pos (dist_pos.mpr h) (by norm_num)
  obtain ⟨δ,hd,hδ⟩ := Metric.equicontinuousAt_iff.mp (eq (f base)) ε he
  obtain ⟨n,hn⟩ := near_base f hf δ hd
  have close (x : X) (hx : atN n x = 0) (t : ℤ) :
      dist (f (go t base)) (f (go t x)) < ε := by
    have a := hδ _ (hn _ hx) t
    rw [lift_iter S.toEquiv f hS, lift_iter S.toEquiv f hS] at a
    exact a
  have almost (x : X) (t : ℤ) (hx : atN n x = 0) (ht : atN n (go t x) = 0) (u : X) :
      dist (f u) (f (go t u)) ≤ ε+ε := by
    refine (dense_go x).induction_on (p := fun v => dist (f v) (f (go t v)) ≤ ε+ε) u
      (isClosed_le (hf.dist (hf.comp (ctgo t))) continuous_const) ?_
    intro i
    rw [← go_add,add_comm t,go_add]
    exact (dist_triangle_left _ _ (f (go i base))).trans
      (add_le_add ((close x hx i).le)
        ((close _ ht i).le))
  obtain ⟨d,x,y,hx,hx',hy,hy'⟩ := returns n
  have h1 := almost x (↑d+1) hx hx' z
  have h2 := almost y d hy hy' (T z)
  rw [go_add,go_one] at h1
  have hh := dist_triangle_left (f z) (f (T z)) (f (go d (T z)))
  rw [dist_comm (f (go d (T z))) (f z), dist_comm (f (go d (T z))) (f (T z))] at hh
  unfold ε at *
  linarith

end Spin

namespace Spin
open Set Topology OMA.S_mo_361055

def traceOf (g : X → ℝ) (x : X) (i : ℤ) := g (go i x)
def realShift : (ℤ → ℝ) ≃ₜ (ℤ → ℝ) where
  toFun x i := x (i+1)
  invFun x i := x (i-1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

lemma real_move (g : X → ℝ) (x : X) :
    realShift (traceOf g x) = traceOf g (T x) := by
  funext i
  change g (go (i+1) x) = _
  rw [go_add,go_one]; rfl

def onRange (g : X → ℝ) : range (traceOf g) ≃ₜ range (traceOf g) :=
  realShift.subtype fun x => by
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨T y,(real_move g y).symm⟩
    · rintro ⟨y,hy⟩
      exact ⟨T.symm y, realShift.injective (by rw [real_move,T.apply_symm_apply,hy])⟩

theorem counter : ¬ (∀ (k : ℕ) (X : Set (ℤ → Fin k)) (Y : Type) [MetricSpace Y] [CompactSpace Y]
      [ConnectedSpace Y] (S : Y ≃ₜ Y) (π : X → Y),
      IsMinimalSubshift k X → LinearComplexity k X →
      (∀ y : Y, Dense (Set.range fun n : ℤ => ((S.toEquiv : Equiv.Perm Y) ^ n) y)) →
      Continuous π → Function.Surjective π →
      (∀ x : X, ∀ hx : shift k x.1 ∈ X, π ⟨shift k x.1, hx⟩ = S (π x)) →
      Equicontinuous (fun n : ℤ => (((S.toEquiv : Equiv.Perm Y) ^ n : Equiv.Perm Y) : Y → Y))) := by
  intro H
  obtain ⟨g,hg,hr,a,b,hab⟩ := obs
  let Y := range (traceOf g)
  let f : X → Y := rangeFactorization (traceOf g)
  have hc : Continuous (traceOf g) := continuous_pi fun i => hg.comp (ctgo i)
  have hf : Continuous f := hc.rangeFactorization
  have hs : Function.Surjective f := rangeFactorization_surjective
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_range hc)
  let : ConnectedSpace Y := connected_factor f hf hs (by
    intro x y he
    exact Subtype.ext (funext fun i => hr _ _ (grel he i)))
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let S : Y ≃ₜ Y := onRange g
  have lift (x : X) : S (f x) = f (T x) := Subtype.ext (real_move g x)
  have eq := H 2 (range code) Y S (f ∘ symb.symm) minimal linear (by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    change DenseRange (fun i : ℤ => (S.toEquiv ^ i) (f x))
    simp_rw [lift_iter S.toEquiv f lift]
    exact hs.denseRange.comp (dense_go x) hf) (hf.comp symb.symm.continuous)
    (hs.comp symb.symm.surjective) (by
      intro u
      obtain ⟨x,rfl⟩ := symb.surjective u
      intro hx
      have ex : (⟨shift 2 (symb x).val,hx⟩ : range code) = symb (T x) :=
        Subtype.ext (code_shift x)
      rw [ex,Function.comp_apply,Function.comp_apply,symb.symm_apply_apply,
        symb.symm_apply_apply,lift])
  have fix (x : X) : f x = f (T x) := obstruction S f hf lift eq x
  have all (i : ℤ) : f (go i a) = f a := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [add_comm,go_add,go_one,← fix,ih]
    | pred i ih => rw [sub_eq_add_neg,add_comm,go_add,go_neg,fix (T.symm _),T.apply_symm_apply,ih]
  have e : f b = f a := (dense_go a).induction_on (p := fun x => f x = f a) b
    (isClosed_eq hf continuous_const) all
  have h0 : g (go 0 b) = g (go 0 a) := congrFun (congrArg Subtype.val e) 0
  exact hab (by simpa using h0.symm)
end Spin

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361055.main) := by
  exact Spin.counter
