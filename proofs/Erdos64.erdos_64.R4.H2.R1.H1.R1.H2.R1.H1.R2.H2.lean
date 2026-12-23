import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @longvvy
/-!
Follow decagons meeting along single edges. At a first nonconsecutive
contact, a short initial arc and two complementary arcs close a ladder.
Each further cell contributes either a single edge or a seven-edge path,
with a possible change of endpoint along the shared edge.
The short path and incidence lemmas adapt the girth-twelve H3 proof.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V}

abbrev Ring10 (V : Type) := Fin 10 → V

structure Good (G : SimpleGraph V) (c : Ring10 V) : Prop where
  inj : Injective c
  step : ∀ i, G.Adj (c i) (c (i+1))

def Girth (G : SimpleGraph V) := ∀ n : ℕ, 3 ≤ n → n < 10 → ¬cycleGraph n ⊑ G

lemma makeCycle {n : ℕ} [NeZero n] (c : Fin n → V) (hi : Injective c)
    (hs : ∀ i, G.Adj (c i) (c (i+1))) : cycleGraph n ⊑ G := by
  refine ⟨{ toHom := {toFun := c, map_rel' := ?_}, injective' := hi }⟩
  intro i j hij
  obtain _|_|n := n
  · exact (NeZero.ne 0 rfl).elim
  · exact (hij.ne (Fin.ext (by omega : i.val=j.val))).elim
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hs j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hs i

structure Path (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  step : ∀ i, i < n → G.Adj (p i) (p (i+1))
  nb : ∀ i, i+1 < n → p i ≠ p (i+2)

lemma Path.ne (hg : Girth G) {n : ℕ} {p : ℕ → V} (hp : Path G p n)
    (hn : 0 < n) (h : n < 10) : p 0 ≠ p n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro he
    have h3 : 3 ≤ n := by
      by_contra! hh
      interval_cases n
      · exact (hp.step 0 (by decide)).ne he
      · exact hp.nb 0 (by decide) he
    have : NeZero n := ⟨by omega⟩
    have hdiff (i j : Fin n) (hij : i.val < j.val) : p i.val ≠ p j.val := by
      have hq : Path G (fun k => p (i.val+k)) (j.val-i.val) := by
        constructor
        · intro k hk
          exact hp.step (i.val+k) (by omega)
        · intro k hk
          exact hp.nb (i.val+k) (by omega)
      simpa only [Nat.add_zero, Nat.add_sub_of_le hij.le] using
        ih _ (by omega) hq (by omega) (by omega)
    apply hg n h3 h
    apply makeCycle (fun i => p i.val)
    · intro i j hij
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (hdiff i j hlt hij).elim
      · exact Fin.ext heq
      · exact (hdiff j i hgt hij.symm).elim
    · intro i
      have ht := hp.step i.val i.isLt
      rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
      by_cases hc : i.val + 1 < n
      · rwa [Nat.mod_eq_of_lt hc]
      · have hh : i.val+1=n := by omega
        rw [hh, Nat.mod_self, he]
        rwa [hh] at ht

lemma Path.fork (hg : Girth G) {p q : ℕ → V} {m n : ℕ}
    (hp : Path G p m) (hq : Path G q n) (h0 : p 0 = q 0)
    (hd : p 1 ≠ q 1) (hm : 0 < m) (hn : 0 < n) (hl : m+n < 10) : p m ≠ q n := by
  let f := fun i => if i < m then p (m-i) else q (i-m)
  have h1 (i) (hi : i ≤ m) : f i = p (m-i) := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [f,h0]
    · simp [f,hh]
  have h2 (i) (hi : m ≤ i) : f i = q (i-m) := by simp [f, not_lt.mpr hi]
  have hf : Path G f (m+n) := by
    constructor
    · intro i hi
      by_cases h : i < m
      · rw [h1 i h.le, h1 (i+1) h, show m-i = m-(i+1)+1 by omega]
        exact (hp.step _ (by omega)).symm
      · rw [h2 i (by omega), h2 (i+1) (by omega), show i+1-m=i-m+1 by omega]
        exact hq.step _ (by omega)
    · intro i hi
      by_cases h : i+2 ≤ m
      · rw [h1 i (by omega), h1 (i+2) h, show m-i = m-(i+2)+2 by omega]
        exact (hp.nb _ (by omega)).symm
      by_cases h' : m ≤ i
      · rw [h2 i h', h2 (i+2) (by omega), show i+2-m=i-m+2 by omega]
        exact hq.nb _ (by omega)
      rw [h1 i (by omega), h2 (i+2) (by omega), show m-i=1 by omega, show i+2-m=1 by omega]
      exact hd
  simpa only [h1 0 (by omega), h2 (m+n) (by omega), Nat.sub_zero, Nat.add_sub_cancel_left]
    using hf.ne hg (by omega) hl

def flip (c : Ring10 V) : Ring10 V := fun i => c (-i)
def shift (c : Ring10 V) : Ring10 V := fun i => c (i+1)
def rev (c : Ring10 V) : Ring10 V := fun i => c (1-i)
lemma Good.flip {c : Ring10 V} (h : Good G c) : Good G (flip c) := by
  refine ⟨h.inj.comp neg_injective, fun i => ?_⟩
  simpa [Decagon.flip, neg_add, add_comm, add_left_comm, add_assoc] using (h.step (-(i+1))).symm
lemma Good.shift {c : Ring10 V} (h : Good G c) : Good G (shift c) :=
  ⟨h.inj.comp (add_left_injective 1), fun i => h.step (i+1)⟩
lemma Good.rev {c : Ring10 V} (h : Good G c) : Good G (rev c) := by
  unfold Decagon.rev
  simp_rw [sub_eq_neg_add]
  exact h.shift.flip
lemma Good.path {c : Ring10 V} (h : Good G c) (n : ℕ) :
    Path G (fun i => c (i : Fin 10)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 10)
  · intro i _ he
    have := h.inj he
    have hne : ∀ t : Fin 10, t ≠ t + 2 := by decide
    apply hne (i : Fin 10)
    simp at this

variable {a b c : Ring10 V}

lemma Good.apart (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) (i j : Fin 10)
    (hi : i ≠ 0) (hj : j ≠ 0) (hl : i.val+j.val < 10) : a i ≠ b j := by
  have h := Path.fork hg (ha.path i.val) (hb.path j.val) (by simpa) (by simpa)
    (by omega) (by omega) hl
  simpa using h

lemma Good.separate (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≠ b 2) (h9 : a 9 ≠ b 9)
    (i j : Fin 10) (he : a i = b j) : i = 0 ∨ i = 1 := by
  by_contra! hi
  have hj : j ≠ 0 ∧ j ≠ 1 := by
    constructor
    · rintro rfl
      exact hi.1 (ha.inj (he.trans h0.symm))
    · rintro rfl
      exact hi.2 (ha.inj (he.trans h1.symm))
  by_cases h : i.val + j.val < 12
  · have hh : ∀ i j : Fin 10, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i.val+j.val < 12 →
        i-1 ≠ 0 ∧ j-1 ≠ 0 ∧ (i-1).val+(j-1).val < 10 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hi.2 hj.1 hj.2 h
    exact ha.shift.apart hb.shift hg h1 h2 (i-1) (j-1) h3 h4 h5 (by simpa [Decagon.shift] using he)
  · have hh : ∀ i j : Fin 10, i ≠ 0 → j ≠ 0 → 12 ≤ i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 10 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hj.1 (by omega)
    exact ha.flip.apart hb.flip hg h0 h9 (-i) (-j) h3 h4 h5 (by simpa [Decagon.flip] using he)


-- A necessary condition on every cycle length if the conclusion fails.
def ok (k : ℕ) : Bool := decide (10 ≤ k ∧ k % 2 = 0 ∧ k ≠ 16 ∧ k ≠ 32 ∧ k ≠ 64 ∧ k ≠ 128)
def safe (t : Bool) : ℕ → Bool → ℕ → Bool
  | 0, s, k => ok (k + if s = t then 0 else 1)
  | n+1, s, k => safe t n false (k + if s then 1 else 2) &&
                 safe t n true (k + if s then 8 else 7)

-- p steps from the last edge to first contact, then r or 9-r steps
-- to the two endpoints of the first edge. The terminal endpoint is t.
def pairOK (n p r : ℕ) (t : Bool) := safe t n false (p+r) && safe t n true (p+(9-r))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
lemma ledger : ∀ m : Fin 8, ∀ p : Fin 8, ∀ r : Fin 8, ∀ t : Bool,
    pairOK (m.val+1) (p.val+1) (r.val+1) t = true →
      ((t = false ∧ (5 ≤ p.val+1) ∧ (p.val+1 = 5 → r.val+1 = 5) ∧ (p.val+1 = 6 → r.val+1 ≠ 2)) ∨
       (t = true ∧ (3 ≤ p.val+1) ∧ (p.val+1 = 3 → r.val+1 = 2) ∧ (p.val+1 = 4 → r.val+1 ≠ 5))) := by decide +kernel

-- Keep the full dyadic exclusion for arbitrarily long ladders.
def Clear (k : ℕ) := ok k = true ∧ ∀ j : ℕ, 2 ≤ j → k ≠ 2^j
def Free (t : Bool) : ℕ → Bool → ℕ → Prop
  | 0, s, k => Clear (k + if s = t then 0 else 1)
  | n+1, s, k => Free t n false (k + if s then 1 else 2) ∧
                 Free t n true (k + if s then 8 else 7)

lemma test {t s n k} (h : Free t n s k) : safe t n s k = true := by
  induction n generalizing s k with
  | zero => exact h.1
  | succ n ih =>
    rw [Free] at h
    exact Bool.and_eq_true_iff.mpr ⟨ih h.1, ih h.2⟩

-- Possible increments in units of two beyond the all-short traversal.
def hit : ℕ → Bool → ℕ → Bool
  | 0, _, d => decide (d = 0)
  | n+1, s, d => if n = 0 then decide (d = 0) else hit n false d ||
    (decide ((if s then 3 else 2) ≤ d) && hit n true (d - if s then 3 else 2))

lemma hits {n : ℕ} (hn : 6 ≤ n) (s : Bool) (d : ℕ)
    (lo : d = 0 ∨ d = 2 ∨ (s = true ∧ d = 3) ∨ 4 ≤ d) (hi : d + (if s then 9 else 10) ≤ 3*n) : hit n s d = true := by
  induction n, hn using Nat.le_induction generalizing s d with
  | base =>
    have small : ∀ j : Fin 10, ∀ b : Bool,
        (j.val = 0 ∨ j.val = 2 ∨ (b = true ∧ j.val = 3) ∨ 4 ≤ j.val) → j.val + (if b then 9 else 10) ≤ 18 → hit 6 b j.val = true := by decide
    exact small ⟨d,by split at hi <;> omega⟩ s lo hi
  | succ n hn ih =>
    rw [hit, if_neg (by omega), Bool.or_eq_true]
    by_cases e : s = true ∧ d = 3
    · right
      obtain ⟨rfl,rfl⟩ := e
      exact Bool.and_eq_true_iff.mpr ⟨by decide, ih true 0 (by simp) (by simp; omega)⟩
    by_cases h : d + 10 ≤ 3*n
    · exact Or.inl (ih false d (by grind) h)
    right
    rw [Bool.and_eq_true_iff, decide_eq_true_eq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
      constructor <;> first | omega | apply ih <;> simp <;> omega

lemma reach {t s n k d} (h : Free t n s k) (u : hit n s d = true) (hn : 0 < n) :
    Clear (k + (if s then 1 else 2) + 2*(n-1) + 2*d + if false = t then 0 else 1) := by
  induction n generalizing k s d with
  | zero => omega
  | succ n ih =>
    rw [Free] at h
    rcases n with _|n
    · simp [hit] at u
      subst d
      simpa [Free] using h.1
    rw [hit, if_neg (by omega), Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq] at u
    rcases u with u | ⟨hlo,u⟩
    · convert ih h.1 u (by omega) using 1
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · convert ih h.2 u (by omega) using 1
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

lemma long {n k : ℕ} {t : Bool} (hn : 9 ≤ n) (hk : 2 ≤ k) (hu : k ≤ 16)
    (h : Free t n true k) : False := by
  let A := k + 1 + 2*(n-1) + (if false = t then 0 else 1)
  have hA : 2*n+1 ≤ A ∧ A ≤ 2*n+16 := by unfold A; split <;> omega
  have ev : A % 2 = 0 := by
    have hz := (reach h (hits (by omega) true 0 (by simp) (by simp; omega)) (by omega)).1
    simp [ok] at hz
    simpa [A] using hz.2.1
  obtain ⟨j,hj,hl,hr⟩ : ∃ j : ℕ, 2 ≤ j ∧ A+4 ≤ 2^j ∧ 2^j ≤ A+6*n-18 := by
    by_cases hs : A ≤ 28
    · exact ⟨5,by decide,by norm_num; omega,by norm_num; omega⟩
    by_cases hs' : n ≤ 10
    · exact ⟨6,by decide,by norm_num; omega,by norm_num; omega⟩
    let j := Nat.clog 2 (A+4)
    have hl : A+4 ≤ 2^j := Nat.le_pow_clog (by decide) _
    have hj : 2 ≤ j := by
      by_contra! hh
      interval_cases j <;> norm_num at hl <;> omega
    have hh : 2^(j-1) < A+4 := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) (show 1 < A+4 by omega)
    refine ⟨j,hj,hl,?_⟩
    rw [show 2^j = 2^(j-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    omega
  have ee : 2^j % 2 = 0 := by
    rw [show 2^j = 2^(j-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    omega
  let d := (2^j - A)/2
  have hd : 2 ≤ d ∧ d + 9 ≤ 3*n ∧ A + 2*d = 2^j := by unfold d; omega
  have u := hits (n:=n) (by omega) true d (by simp; omega) (by simpa using hd.2.1)
  apply (reach h u (by omega)).2 j hj
  unfold A at hd
  simp only [↓reduceIte]
  omega

def Road (G : SimpleGraph V) (S : V → Prop) (x y : V) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧
    (∀ i, i < n → G.Adj (f i) (f (i+1))) ∧
    (∀ i, i < n → S (f i)) ∧ ∀ i j, i < j → j < n → f i ≠ f j

variable {S T U : V → Prop} {x y z : V} {m n : ℕ}

lemma Road.join (h : Road G S x y m) (g : Road G T y z n)
    (hd : ∀ v, S v → T v → False) (hs : ∀ v, S v → U v)
    (ht : ∀ v, T v → U v) : Road G U x z (m+n) := by
  obtain ⟨a,rfl,ha,ea,sa,ia⟩ := h
  obtain ⟨b,hb,rfl,eb,sb,ib⟩ := g
  let f := fun i => if i < m then a i else b (i-m)
  have l (i) (hi : i ≤ m) : f i = a i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [f,ha,hb]
    · simp [f,h]
  have r (i) (hi : m ≤ i) : f i = b (i-m) := by simp [f,not_lt.mpr hi]
  refine ⟨f,l 0 (by omega),by rw [r _ (by omega),Nat.add_sub_cancel_left],?_,?_,?_⟩
  · intro i hi
    by_cases h : i < m
    · rw [l i h.le,l _ h]; exact ea i h
    rw [r _ (by omega),r _ (by omega),show i+1-m=i-m+1 by omega]
    exact eb _ (by omega)
  · intro i hi
    by_cases h : i < m
    · rw [l i h.le]; exact hs _ (sa i h)
    rw [r _ (by omega)]; exact ht _ (sb _ (by omega))
  · intro i j hij hj
    by_cases h : j < m
    · rw [l i (by omega),l j h.le]; exact ia _ _ hij h
    rw [r j (by omega)]
    by_cases e : i < m
    · rw [l i e.le]
      intro he
      exact hd _ (he ▸ sa i e) (sb (j-m) (by omega))
    rw [r i (by omega)]
    exact ib _ _ (by omega) (by omega)

lemma Road.close (h : Road G S x x n) (hn : 3 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨f,rfl,he,hs,_,hi⟩ := h
  have : NeZero n := ⟨by omega⟩
  apply makeCycle (fun i => f i.val)
  · intro i j hij
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (hi _ _ h j.isLt hij).elim
    · exact Fin.ext h
    · exact (hi _ _ h i.isLt hij.symm).elim
  intro i
  have e := hs i i.isLt
  rw [Fin.val_add,show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
  by_cases u : i.val+1 < n
  · rwa [Nat.mod_eq_of_lt u]
  rw [show i.val+1=n by omega,Nat.mod_self,← he]
  rwa [show i.val+1=n by omega] at e

lemma Good.arc (hc : Good G c) (n : ℕ) (hn : n ≤ 10)
    (hs : ∀ i : ℕ, i < n → S (c i)) : Road G S (c 0) (c n) n := by
  refine ⟨fun i => c i,by simp,rfl,(hc.path n).step,hs,?_⟩
  intro i j hij hj he
  have he' := congrArg Fin.val (hc.inj he)
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 10 by omega),
    Nat.mod_eq_of_lt (show j < 10 by omega)] at he'
  omega

def port (c : Ring10 V) (s : Bool) := c (if s then 1 else 0)
def back (c : Ring10 V) (s : Bool) := c (if s then 3 else 2)
def strip (c : Ring10 V) (v : V) := ∃ i, i ≠ 2 ∧ i ≠ 3 ∧ c i = v

lemma traverse (hc : Good G c) (s b : Bool) :
    Road G (strip c) (port c s) (back c b)
      (if b then (if s then 8 else 7) else (if s then 1 else 2)) := by
  cases s <;> cases b
  · apply hc.arc 2 (by decide)
    intro i hi; exact ⟨i,by interval_cases i <;> decide,by interval_cases i <;> decide,rfl⟩
  · apply hc.flip.arc 7 (by decide)
    intro i hi; exact ⟨-i,by interval_cases i <;> decide,by interval_cases i <;> decide,rfl⟩
  · apply hc.shift.arc 1 (by decide)
    intro i hi; exact ⟨i+1,by interval_cases i; decide,by interval_cases i; decide,rfl⟩
  · apply hc.rev.arc 8 (by decide)
    intro i hi; exact ⟨1-i,by interval_cases i <;> decide,by interval_cases i <;> decide,rfl⟩

-- Orient consecutive faces so the old edge 2→3 becomes 0→1.
-- The two inequalities and girth exclude every additional common vertex.
structure Next (a b : Ring10 V) : Prop where
  e : a 2 = b 0
  f : a 3 = b 1
  l : a 1 ≠ b 9
  r : a 4 ≠ b 2

lemma Next.out (h : Next a b) (s) : back a s = port b s := by
  cases s
  · exact h.e
  · exact h.f

lemma Next.only (h : Next a b) (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (i j) (he : a i = b j) : (i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1) := by
  have hu : shift (shift a) (i-2) = b j := by
    simpa [shift,add_assoc,show (1:Fin 10)+1=2 by decide] using he
  have hs := ha.shift.shift.separate hb hg h.e h.f h.r h.l _ _ hu
  have ht := hb.separate ha.shift.shift hg h.e.symm h.f.symm h.r.symm h.l.symm _ _ hu.symm
  exact ⟨(by decide : ∀ i : Fin 10, i-2=0 ∨ i-2=1 → i=2 ∨ i=3) i hs, ht⟩

def NoPower (G : SimpleGraph V) := ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G
structure Laws (G : SimpleGraph V) : Prop where
  hg : Girth G
  odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G
  np : NoPower G

lemma Laws.clear (L : Laws G) (hn : 3 ≤ n) (hc : cycleGraph n ⊑ G) : Clear n := by
  have low : 10 ≤ n := by by_contra! h; exact L.hg n hn h hc
  have hev : n % 2 = 0 := by
    by_contra h
    apply L.odd (n/2) (by omega)
    rwa [show 2*(n/2)+1=n by omega]
  have np : ∀ k : ℕ, 2 ≤ k → n ≠ 2^k := by
    rintro k hk rfl
    exact L.np _ hk hc
  exact ⟨decide_eq_true ⟨low,hev,np 4 (by decide),np 5 (by decide),
    np 6 (by decide),np 7 (by decide)⟩,np⟩

structure Row (G : SimpleGraph V) (f : ℕ → Ring10 V) (N : ℕ) : Prop where
  good : ∀ i, Good G (f i)
  next : ∀ i, Next (f i) (f (i+1))
  gap : ∀ i j, i+2 ≤ j → j < i+N+1 → ∀ u v, f i u ≠ f j v

variable {f : ℕ → Ring10 V} {N : ℕ}

-- Every cell except the final one reserves its eight non-exit vertices.
def avoid (f : ℕ → Ring10 V) (N i : ℕ) (t : Bool) (x : V) :=
  (∀ j, i ≤ j → j ≤ N → ¬strip (f j) x) ∧ x ≠ port (f (N+1)) (!t)

lemma Row.walk (R : Row G f N) (L : Laws G) (t : Bool)
    (n i : ℕ) (hi : 1 ≤ i) (he : i+n=N+1) (s : Bool) (k : ℕ) (hk : 3 ≤ k+n)
    (p : Road G (avoid f N i t) (port (f (N+1)) t) (port (f i) s) k) :
    Free t n s k := by
  induction n generalizing i s k with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    rw [Nat.add_zero] at hk
    rw [Free]
    by_cases h : s = t
    · subst s
      rw [if_pos rfl, Nat.add_zero]
      exact L.clear hk (p.close hk)
    have u : s = !t := by cases s <;> cases t <;> simp_all
    subst s
    rw [if_neg h]
    let c := f (N+1)
    have a : G.Adj (port c (!t)) (port c t) := by
      cases t
      · exact ((R.good _).step 0).symm
      · exact (R.good _).step 0
    have q : Road G (fun x => x = port c (!t)) (port c (!t)) (port c t) 1 := by
      refine ⟨fun i => if i=0 then port c (!t) else port c t,rfl,rfl,?_,?_,?_⟩
      · intro i h; interval_cases i; exact a
      · intro i h; interval_cases i; rfl
      · intros; omega
    have e := p.join (U:=fun _ => True) q (fun _ hx eq => hx.2 eq)
      (fun _ _ => trivial) (fun _ _ => trivial)
    exact L.clear (by omega) (e.close (by omega))
  | succ n ih =>
    have il : i ≤ N := by omega
    have aux (b : Bool) :
        Free t n b (k + (if b then (if s then 8 else 7) else (if s then 1 else 2))) := by
      apply ih (i+1) (by omega) (by omega) _ _ (by split <;> split <;> omega)
      rw [← (R.next i).out b]
      refine p.join (traverse (R.good i) s b) (fun v h => h.1 i le_rfl il)
        (fun v h => ⟨fun j hj => h.1 j (by omega),h.2⟩) ?_
      rintro v ⟨u,h2,h3,rfl⟩
      have ne (j) (hj : i+1 ≤ j) (hl : j ≤ N+1) (w) : f i u ≠ f j w := by
        intro eq
        rcases hj.eq_or_lt with rfl|lt
        · exact ((R.next i).only (R.good _) (R.good _) L.hg _ _ eq).1.elim h2 h3
        exact R.gap i j lt (by omega) _ _ eq
      exact ⟨fun j hj hl ⟨w,_,_,hw⟩ => ne j hj (by omega) w hw.symm,
        ne _ (by omega) le_rfl _⟩
    rw [Free]
    exact ⟨aux false,aux true⟩

def turnAt (c : Ring10 V) (i : Fin 10) : Ring10 V := fun j => c (i+j)
lemma Good.rot (hc : Good G c) (i : Fin 10) : Good G (turnAt c i) :=
  ⟨hc.inj.comp (add_right_injective i),fun j => by
    simpa [turnAt,add_assoc] using hc.step (i+j)⟩

def coord (c : Ring10 V) (t : Bool) : Ring10 V :=
  if t then shift c else flip c
lemma Good.coord' (hc : Good G c) (t) : Good G (coord c t) := by
  cases t
  · exact hc.flip
  · exact hc.shift

lemma coord_zero (c : Ring10 V) (t) : coord c t 0 = port c t := by cases t <;> rfl
lemma coord_rev (c : Ring10 V) (t) (i : Fin 10) :
    coord c t i = coord c (!t) (9-i) := by
  cases t <;> apply congrArg c <;> fin_cases i <;> rfl

lemma Good.ret (hc : Good G c) (r : ℕ) (hr : r ≤ 8)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → S (c j)) : Road G S (c r) (c 0) r := by
  have hh := (hc.rot r).flip.arc r (S:=S) (by omega) (by
    intro i hi
    have e : (r:Fin 10) + -(i:Fin 10) = ((r-i:ℕ):Fin 10) := by
      interval_cases r <;> interval_cases i <;> rfl
    simpa only [Decagon.flip,turnAt,e] using h (r-i) (by omega) (by omega))
  simpa [Decagon.flip,turnAt] using hh

def headC (f : ℕ → Ring10 V) := turnAt (f 0) 2
def touch (f : ℕ → Ring10 V) (N : ℕ) (t : Bool) (p : ℕ) :=
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ 8 ∧ coord (f (N+1)) t p = coord (headC f) false r

lemma Row.headSafe (R : Row G f N) (L : Laws G) (hn : 1 ≤ N)
    (t u) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 8) :
    avoid f N 1 t (coord (headC f) u i) := by
  obtain ⟨v,hv,hv2,hv3⟩ : ∃ v, coord (headC f) u i = f 0 v ∧ v ≠ 2 ∧ v ≠ 3 := by
    cases u
    · refine ⟨2 + -i,rfl,?_,?_⟩ <;> interval_cases i <;> decide
    · refine ⟨2 + (i+1),rfl,?_,?_⟩ <;> interval_cases i <;> decide
  rw [hv]
  have aux (j) (hj : 1 ≤ j) (hl : j ≤ N) (w) : f 0 v ≠ f j w := by
    intro e
    rcases hj.eq_or_lt with rfl|lt
    · exact ((R.next 0).only (R.good _) (R.good _) L.hg _ _ e).1.elim hv2 hv3
    exact R.gap 0 j lt (by omega) _ _ e
  refine ⟨fun j hj hl ⟨w,_,_,he⟩ => aux j hj hl w he.symm,?_⟩
  rw [← (R.next N).out]
  exact aux N hn le_rfl _

lemma Row.touchOf (R : Row G f N) (L : Laws G) (hn : 1 ≤ N)
    (t) (i : ℕ) (v) (he : coord (f (N+1)) t i = f 0 v) : touch f N t i := by
  have h (w) : f 0 v ≠ f 1 w := by
    intro e
    obtain ⟨k,hk⟩ : ∃ k, coord (f (N+1)) t i = f (N+1) k := by
      cases t <;> exact ⟨_,rfl⟩
    have eq := e.symm.trans (he.symm.trans hk)
    rcases hn.eq_or_lt with rfl|lt
    · have h' := ((R.next 1).only (R.good _) (R.good _) L.hg _ _ eq).1
      have h'' := ((R.next 0).only (R.good _) (R.good _) L.hg _ _ e).2
      omega
    exact R.gap 1 (N+1) (by omega) (by omega) _ _ eq
  have h2 : v ≠ 2 := fun e => h 0 (e.symm ▸ (R.next 0).e)
  have h3 : v ≠ 3 := fun e => h 1 (e.symm ▸ (R.next 0).f)
  obtain ⟨j,hj,hj',eq⟩ := (by decide : ∀ v : Fin 10, v ≠ 2 → v ≠ 3 →
    ∃ j : Fin 10, 1 ≤ j.val ∧ j.val ≤ 8 ∧ v = 2 + -j) v h2 h3
  exact ⟨j.val,hj,hj',he.trans (by simp [coord,flip,headC,turnAt,← eq])⟩

lemma Row.bound (R : Row G f N) (L : Laws G) (hn : 1 ≤ N)
    (t : Bool) (p : ℕ) (hp : p ≤ 8) (h : touch f N t p)
    (early : ∀ i, i < p → ¬ touch f N t i) :
    N ≤ 8 ∧ ((t = false ∧ 5 ≤ p ∧ (p = 5 → coord (f (N+1)) t p = coord (headC f) false 5) ∧
      (p = 6 → coord (f (N+1)) t p ≠ coord (headC f) false 2)) ∨
      (t = true ∧ 3 ≤ p ∧ (p = 3 → coord (f (N+1)) t p = coord (headC f) false 2) ∧
      (p = 4 → coord (f (N+1)) t p ≠ coord (headC f) false 5))) := by
  let B := coord (f (N+1)) t
  let A := headC f
  have hb : Good G B := (R.good _).coord' _
  have ha : Good G A := (R.good 0).rot 2
  obtain ⟨r,hr,hu,eq⟩ := h
  have hp' : 1 ≤ p := by
    by_contra! hh
    have h0 := (R.headSafe L hn (!t) false r hr hu).2
    rw [show p=0 by omega,Nat.cast_zero,coord_zero] at eq
    exact h0 (by simpa using eq.symm)
  let D : V → Prop := fun x => ∃ i : ℕ, i < p ∧ B i = x
  have left : Road G D (port (f (N+1)) t) (B p) p := by
    rw [← coord_zero]
    exact hb.arc p (by omega) (fun i hi => ⟨i,hi,rfl⟩)
  have dx (v) (h : D v) (w) : v ≠ f 0 w := by
    obtain ⟨i,hi,rfl⟩ := h
    exact fun e => early i hi (R.touchOf L hn t i w e)
  have ds (v) (h : D v) : avoid f N 1 t v := by
    obtain ⟨i,hi,rfl⟩ := h
    obtain ⟨k,hk⟩ : ∃ k, B i = f (N+1) k := by cases t <;> exact ⟨_,rfl⟩
    constructor
    · rintro j hj hl ⟨w,hw2,hw3,hw⟩
      rcases hl.eq_or_lt with rfl|lt
      · exact ((R.next j).only (R.good _) (R.good _) L.hg _ _ (hw.trans hk)).1.elim hw2 hw3
      exact R.gap j (N+1) (by omega) (by omega) _ _ (hw.trans hk)
    · rw [← coord_zero, coord_rev _ (!t), Bool.not_not]
      intro he
      have e : (i : Fin 10) = 9 := by simpa using hb.inj he
      have hval := congrArg Fin.val e
      simp [Fin.val_natCast,Nat.mod_eq_of_lt (show i < 10 by omega)] at hval
      omega
  have aux (s : Bool) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8)
      (e : B p = coord A s j) : Free t N s (p+j) := by
    let E : V → Prop := fun v => ∃ l : ℕ, 1 ≤ l ∧ l ≤ 8 ∧ coord A s l = v
    have right := (ha.coord' s).ret (S:=E) j hj' (fun l hl hu => ⟨l,hl,hu,rfl⟩)
    rw [← e,coord_zero] at right
    have step : port A s = port (f 1) s := by
      cases s
      · exact (R.next 0).e
      · exact (R.next 0).f
    rw [step] at right
    have dd (v) (dv : D v) (ev : E v) : False := by
      obtain ⟨l,_,_,rfl⟩ := ev
      cases s <;> exact dx _ dv _ rfl
    have path := left.join right dd ds (by
      rintro v ⟨l,hl,hu,rfl⟩
      exact R.headSafe L hn _ _ l hl hu)
    exact R.walk L t N 1 (by decide) (by omega) s _ (by omega) path

  have left' := aux false r hr hu eq
  have right' := aux true (9-r) (by omega) (by omega) (eq.trans (by
    rw [coord_rev _ false]
    interval_cases r <;> rfl))
  have hn7 : N ≤ 8 := by
    by_contra! h8
    exact long h8 (by omega) (by omega) right'
  have tab := ledger ⟨N-1,by omega⟩ ⟨p-1,by omega⟩ ⟨r-1,by omega⟩ t
  simp only [Nat.sub_add_cancel hn,Nat.sub_add_cancel hp',Nat.sub_add_cancel hr] at tab
  have out := tab (Bool.and_eq_true_iff.mpr ⟨test left',test right'⟩)
  refine ⟨hn7,?_⟩
  have inj := (ha.coord' false).inj
  have neq (d : Fin 10) (hd : (r:Fin 10) ≠ d) :
      coord (f (N+1)) t p ≠ coord (headC f) false d :=
    fun e => hd (inj (eq.symm.trans e))
  rcases out with ⟨ht,hp,h,h'⟩|⟨ht,hp,h,h'⟩
  · refine Or.inl ⟨ht,hp,fun e => by rw [h e] at eq; exact eq, fun e => neq _ ?_⟩
    have := h' e
    interval_cases r <;> first | decide | omega
  · refine Or.inr ⟨ht,hp,fun e => by rw [h e] at eq; exact eq, fun e => neq _ ?_⟩
    have := h' e
    interval_cases r <;> first | decide | omega

-- The first contacts from opposite ends of the last edge must
-- either coincide or be adjacent. The short ledger rules out both.
lemma Row.absurd (R : Row G f N) (L : Laws G) (hn : 1 ≤ N)
    (u v : Fin 10) (he : f 0 u = f (N+1) v) : False := by
  let a := coord (headC f) false
  let b := coord (f (N+1)) false
  have ha : Good G a := ((R.good 0).rot 2).flip
  have hb : Good G b := (R.good _).flip
  have start : ∃ i, touch f N false i := by
    refine ⟨(-v).val,R.touchOf L hn _ _ u ?_⟩
    simpa [coord,flip] using he.symm
  let p := Nat.find start
  have hp : touch f N false p := Nat.find_spec start
  have small (i) (hi : touch f N false i) (hi' : i ≤ 9) : i ≤ 8 := by
    by_contra! h
    obtain ⟨r,hr,hu,eq⟩ := hi
    rw [show i = 9 by omega] at eq
    exact (R.headSafe L hn false false r hr hu).2 eq.symm
  have hp8 : p ≤ 8 := by
    apply small _ hp
    have up : p ≤ (-v).val := Nat.find_min' start (R.touchOf L hn false (-v).val u
      (by simpa [coord,flip] using he.symm))
    omega
  obtain ⟨_,out⟩ := R.bound L hn false p hp8 hp (fun i hi => Nat.find_min start hi)
  simp only [Bool.false_eq_true,false_and,or_false,true_and] at out
  have inv (j : ℕ) (hj : j ≤ 9) :
      coord (f (N+1)) true j = b (9-j : ℕ) := by
    rw [coord_rev _ true]; interval_cases j <;> rfl
  have backHit : touch f N true (9-p) := by
    obtain ⟨r,hr,hu,eq⟩ := hp
    exact ⟨r,hr,hu,(inv _ (by omega)).trans (by rw [Nat.sub_sub_self (by omega : p ≤ 9)]; exact eq)⟩
  have start' : ∃ j, touch f N true j := ⟨_,backHit⟩
  let q := Nat.find start'
  have hq : q ≤ 9-p := Nat.find_min' start' backHit
  obtain ⟨_,out'⟩ := R.bound L hn true q (by omega) (Nat.find_spec start')
    (fun j hj => Nat.find_min start' hj)
  simp only [Bool.true_eq_false,false_and,false_or,true_and] at out'
  have min1 := out.1
  have min2 := out'.1
  have eqCase (e : p+q=9) : False := by
    have br : coord (f (N+1)) true q = coord (f (N+1)) false p :=
      (inv _ (by omega)).trans (by rw [show 9-q=p by omega])
    by_cases h : p=5
    · exact out'.2.2 (by omega) (br.trans (out.2.1 h))
    exact out.2.2 (by omega) (br.symm.trans (out'.2.1 (by omega)))
  have pp : p=5 := by by_contra h; exact eqCase (by omega)
  have qq : q=3 := by by_contra h; exact eqCase (by omega)
  have h5 : b 5 = a 5 := by simpa [pp,b,a] using out.2.1 pp
  have h6 : b 6 = a 2 := by
    have e := out'.2.1 qq
    rw [inv _ (by omega),qq] at e
    exact e
  have ad : G.Adj (a 5) (a 2) := by rw [← h5,← h6]; exact hb.step 5
  have p1 : Path G (fun i => if i=0 then a 2 else a 5) 1 := by
    constructor
    · intro i h; interval_cases i; exact ad.symm
    · intros; omega
  exact Path.fork L.hg ((ha.rot 2).path 3) p1 rfl
    (ha.inj.ne (by decide : (3:Fin 10) ≠ 5)) (by decide) (by decide) (by decide) rfl

lemma noRow [Fintype V] (L : Laws G) (g : ℕ → Ring10 V)
    (hg : ∀ i, Good G (g i)) (hs : ∀ i, Next (g i) (g (i+1))) : False := by
  let P (n : ℕ) := ∃ i u v, g i u = g (i+(n+1)+1) v
  have ex : ∃ n, P n := by
    let r : Fin (Fintype.card V+1) → V := fun i => g (2*i.val) 0
    have bad : ¬Injective r := Fintype.not_injective_of_card_lt r (by simp)
    unfold Injective at bad
    push Not at bad
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,ne,he'⟩ := bad
    have he : i ≠ j := fun h => he' (Fin.ext h)
    change g (2*i) 0 = g (2*j) 0 at ne
    rcases lt_or_gt_of_ne he with h|h
    · exact ⟨2*j-2*i-2,2*i,0,0,by rw [show 2*i+(2*j-2*i-2+1)+1=2*j by omega]; exact ne⟩
    · exact ⟨2*i-2*j-2,2*j,0,0,by rw [show 2*j+(2*i-2*j-2+1)+1=2*i by omega]; exact ne.symm⟩
  let n := Nat.find ex
  obtain ⟨i,u,v,h⟩ := Nat.find_spec ex
  let f := fun j => g (i+j)
  have R : Row G f (n+1) := by
    refine ⟨fun j => hg _,fun j => by simpa [f,add_assoc] using hs (i+j),?_⟩
    intro j k hj hk u v e
    apply Nat.find_min ex (show k-j-2 < n by omega)
    refine ⟨i+j,u,v,?_⟩
    rw [show i+j+(k-j-2+1)+1=i+k by omega]
    exact e
  apply R.absurd L (by omega) u v
  simpa only [f,n,Nat.add_zero,add_assoc] using h

variable [Fintype V] [DecidableRel G.Adj]

lemma three (hd : ∀ v, G.degree v = 3) {x u v w z : V}
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) (hz : G.Adj x z)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : z = u ∨ z = v ∨ z = w := by
  have h : ({u,v,w} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hu, hv, hw]
    · rw [G.card_neighborFinset_eq_degree, hd]
      simp [huv, huw, hvw]
  have hh : z ∈ ({u,v,w} : Finset V) := h.symm ▸ (G.mem_neighborFinset x z).mpr hz
  simpa using hh

lemma fourth (hd : ∀ v, G.degree v = 3) {x u v : V}
    (_hu : G.Adj x u) (_hv : G.Adj x v) (hne : u ≠ v) :
    ∃ w, G.Adj x w ∧ u ≠ w ∧ v ≠ w := by
  by_contra! hn
  have h : G.neighborFinset x ⊆ ({u,v} : Finset V) := by
    intro z hz
    by_cases hh : u = z
    · simp [hh]
    · simp [hn z ((G.mem_neighborFinset x z).mp hz) hh]
  have := card_le_card h
  rw [G.card_neighborFinset_eq_degree, hd] at this
  simp [hne] at this

variable (G) in
noncomputable def base (x : V) : Finset (Ring10 V) :=
  univ.filter fun c => Good G c ∧ c 0 = x
variable (G) in
noncomputable def side (x u : V) := (base G x).filter fun c => c 1 = u
variable (G) in
noncomputable def turn (x u v : V) := (side G x u).filter fun c => c 9 = v

variable {u v w : V}
omit [DecidableRel G.Adj] in
lemma mb : c ∈ base G x ↔ Good G c ∧ c 0 = x := by simp [base]
omit [DecidableRel G.Adj] in
lemma ms : c ∈ side G x u ↔ Good G c ∧ c 0 = x ∧ c 1 = u := by
  simp [side,mb,and_assoc]
omit [DecidableRel G.Adj] in
lemma mt : c ∈ turn G x u v ↔ Good G c ∧ c 0 = x ∧ c 1 = u ∧ c 9 = v := by
  simp [turn,ms,and_assoc]

omit [DecidableRel G.Adj] in
lemma symmetricTurn (x u v : V) : (turn G x u v).card = (turn G x v u).card := by
  have aux (r s : V) : (turn G x r s).card ≤ (turn G x s r).card := by
    apply card_le_card_of_injOn flip
    · intro c hc
      obtain ⟨h,h0,h1,h9⟩ := mt.mp hc
      exact mt.mpr ⟨h.flip,h0,h9,h1⟩
    · intro a _ b _ he
      funext i
      simpa [flip] using congrFun he (-i)
  exact le_antisymm (aux u v) (aux v u)

omit [DecidableRel G.Adj] in
lemma symmetricSide (x u : V) : (side G x u).card = (side G u x).card := by
  have aux (r s : V) : (side G r s).card ≤ (side G s r).card := by
    apply card_le_card_of_injOn rev
    · intro c hc
      obtain ⟨h,h0,h1⟩ := ms.mp hc
      exact ms.mpr ⟨h.rev,h1,h0⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  exact le_antisymm (aux x u) (aux u x)

omit [DecidableRel G.Adj] in
lemma uniform (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (x y : V) :
    (base G x).card = (base G y).card := by
  have aux (x y : V) : (base G x).card ≤ (base G y).card := by
    obtain ⟨g,rfl⟩ := ht x y
    apply card_le_card_of_injOn (fun c => g ∘ c)
    · intro c hc
      obtain ⟨h,he⟩ := mb.mp hc
      exact mb.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
        congrArg g he⟩
    · intro a _ b _ he
      exact funext fun i => g.injective (congrFun he i)
  exact le_antisymm (aux x y) (aux y x)

structure Star (G : SimpleGraph V) (x y u v : V) : Prop where
  e : G.Adj x y
  f : G.Adj x u
  g : G.Adj x v
  ne1 : y ≠ u
  ne2 : y ≠ v
  ne3 : u ≠ v

omit [Fintype V] [DecidableRel G.Adj] in
lemma Star.sw (h : Star G x y u v) : Star G x y v u :=
  ⟨h.e,h.g,h.f,h.ne2,h.ne1,h.ne3.symm⟩
omit [Fintype V] [DecidableRel G.Adj] in
lemma Star.tr (h : Star G x y u v) : Star G x u y v :=
  ⟨h.f,h.e,h.g,h.ne1.symm,h.ne3,h.ne2⟩

lemma Star.split (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (side G x y).card = (turn G x y u).card + (turn G x y v).card := by
  have he : side G x y = turn G x y u ∪ turn G x y v := by
    ext c
    rw [ms, mem_union, mt, mt]
    constructor
    · rintro ⟨hc,h0,h1⟩
      have adj : G.Adj x (c 9) := by rw [← h0]; exact (hc.step 9).symm
      rcases three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3 with hy|hu|hv
      · exact (hc.inj.ne (by decide : (9 : Fin 10) ≠ 1) (hy.trans h1.symm)).elim
      · exact Or.inl ⟨hc,h0,h1,hu⟩
      · exact Or.inr ⟨hc,h0,h1,hv⟩
    · tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    h.ne3 ((mt.mp ha).2.2.2.symm.trans (mt.mp hb).2.2.2)

lemma Star.total (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (base G x).card = 2 * ((side G x y).card + (turn G x u v).card) := by
  have he : base G x = side G x y ∪ (side G x u ∪ side G x v) := by
    ext c
    simp only [mb, mem_union, ms]
    constructor
    · rintro ⟨hc,h0⟩
      have adj : G.Adj x (c 1) := by rw [← h0]; exact hc.step 0
      have := three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3
      tauto
    · tauto
  have dd (r s : V) (hne : r ≠ s) : Disjoint (side G x r) (side G x s) :=
    disjoint_left.mpr fun _ ha hb => hne ((ms.mp ha).2.2.symm.trans (ms.mp hb).2.2)
  rw [he,card_union_of_disjoint (disjoint_union_right.mpr ⟨dd y u h.ne1,dd y v h.ne2⟩),
    card_union_of_disjoint (dd u v h.ne3),h.tr.split hd,h.sw.tr.split hd,h.split hd,
    symmetricTurn x u y, symmetricTurn x v y, symmetricTurn x v u]
  omega

def Least (G : SimpleGraph V) (x y : V) :=
  ∀ i j, G.Adj i j → (side G x y).card ≤ (side G i j).card

omit [DecidableRel G.Adj] in
lemma Least.symm (h : Least G x y) : Least G y x := by
  intro i j hij
  rw [symmetricSide]
  exact h i j hij

lemma biggest (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (h : Star G x y u v) (hl : Least G x y) {t r s p : V} (h' : Star G t r s p) :
    (turn G t s p).card ≤ (turn G x u v).card := by
  have := uniform ht x t
  rw [h.total hd,h'.total hd] at this
  have := hl t r h'.e
  omega

-- At a port u next to the least-used edge, both continuations must occur
-- among the cycles omitting y, with the possible exception of an empty turn.
lemma detour (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (h : Star G x y u v) (hl : Least G x y) (hc : c ∈ turn G x u y) :
    ∃ a ∈ turn G x u v, a 2 ≠ c 2 := by
  by_contra! hall
  obtain ⟨hc',h0,h1,hlast⟩ := mt.mp hc
  have hu : G.Adj u (c 2) := by rw [← h1]; exact hc'.step 1
  have hn : x ≠ c 2 := by rw [← h0]; exact hc'.inj.ne (by decide)
  obtain ⟨t,hat,htx,ht2⟩ := fourth hd h.f.symm hu hn
  have hstar : Star G u t x (c 2) := ⟨hat,h.f.symm,hu,htx.symm,ht2.symm,hn⟩
  have bound := biggest hd ht h hl hstar
  have le : (insert c (turn G x u v)).card ≤ (turn G u x (c 2)).card := by
    apply card_le_card_of_injOn rev
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mt.mpr ⟨hc'.rev,h1,h0,rfl⟩
      · obtain ⟨ha',ha0,ha1,_⟩ := mt.mp ha
        exact mt.mpr ⟨ha'.rev,ha1,ha0,hall a ha⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  have hn : c ∉ turn G x u v := fun hh => h.ne2 (hlast.symm.trans (mt.mp hh).2.2.2)
  rw [card_insert_of_notMem hn] at le
  omega

omit [DecidableRel G.Adj] in
lemma side_le_of_map {x y : V} (g : G ≃g G) :
    (side G x y).card ≤ (side G (g x) (g y)).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨h,h0,h1⟩ := ms.mp hc
    exact ms.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
      congrArg g h0,congrArg g h1⟩
  · intro a _ b _ he
    exact funext fun i => g.injective (congrFun he i)


structure Frame (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  law : Laws G
  deg : ∀ v, G.degree v = 3
  vt : ∀ x y, ∃ g : G ≃g G, g x = y
  used : ∀ x y, G.Adj x y → (side G x y).Nonempty
  ov : ∀ a b, Good G a → Good G b → a 0 = b 0 → a 1 = b 1 → a 2 = b 2 →
    a 3 = b 3 ∨ a 9 = b 9

def High (G : SimpleGraph V) (x y : V) :=
  ∀ i j, G.Adj i j → (side G i j).card ≤ (side G x y).card

omit [DecidableRel G.Adj] in
lemma High.symm (h : High G x y) : High G y x := by
  intro i j hij
  rw [symmetricSide y x]
  exact h i j hij

omit [DecidableRel G.Adj] in
lemma side_map (g : G ≃g G) (x y) :
    (side G (g x) (g y)).card = (side G x y).card :=
  le_antisymm (by simpa using side_le_of_map (x:=g x) (y:=g y) g.symm)
    (side_le_of_map g)

omit [DecidableRel G.Adj] in
lemma High.map (g : G ≃g G) (h : High G x y) : High G (g x) (g y) :=
  fun _ _ hij => (h _ _ hij).trans_eq (side_map g x y).symm

lemma extreme (S : Frame G) (x : V) (e : G.Adj x y) :
    (∃ u, G.Adj x u ∧ Least G x u) ∧ ∃ v, G.Adj x v ∧ High G x v := by
  have h : (G.neighborFinset x).Nonempty := ⟨y,(G.mem_neighborFinset x y).mpr e⟩
  obtain ⟨u,hu,lu⟩ := exists_min_image _ (fun z => (side G x z).card) h
  obtain ⟨v,hv,lv⟩ := exists_max_image _ (fun z => (side G x z).card) h
  refine ⟨⟨u,(G.mem_neighborFinset x u).mp hu,?_⟩,v,(G.mem_neighborFinset x v).mp hv,?_⟩
  · intro i j hij
    obtain ⟨g,rfl⟩ := S.vt i x
    rw [← side_map g i j]
    exact lu (g j) ((G.mem_neighborFinset _ _).mpr (g.map_rel_iff.mpr hij))
  · intro i j hij
    obtain ⟨g,rfl⟩ := S.vt i x
    rw [← side_map g i j]
    exact lv (g j) ((G.mem_neighborFinset _ _).mpr (g.map_rel_iff.mpr hij))

lemma Star.count (S : Frame G) (h : Star G x y u v) :
    2 * (turn G x y u).card + (base G x).card =
    2 * ((side G x y).card + (side G x u).card) := by
  rw [h.total S.deg,h.tr.split S.deg,symmetricTurn x u y]
  omega

lemma highTurn (S : Frame G) (e : G.Adj x y) (a : G.Adj x u) (hn : y ≠ u)
    (hh : High G x y) : (turn G x y u).Nonempty := by
  obtain ⟨v,hv,h1,h2⟩ := fourth S.deg e a hn
  have h : Star G x y u v := ⟨e,a,hv,hn,h1,h2⟩
  have le := hh _ _ hv
  have pos := card_pos.mpr (S.used _ _ a)
  rw [h.tr.split S.deg,symmetricTurn x u y] at pos
  rw [h.split S.deg,h.sw.tr.split S.deg,symmetricTurn x v y,symmetricTurn x v u] at le
  exact card_pos.mp (by omega)

lemma compareTurn (S : Frame G) (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y v)
    (hn : y ≠ u) (hm : x ≠ v) (hh : High G x u) :
    (turn G y x v).card ≤ (turn G x y u).card ∧
    ((turn G x y u).card ≤ (turn G y x v).card → High G y v) := by
  obtain ⟨r,hr,h1,h2⟩ := fourth S.deg e a hn
  obtain ⟨s,hs,h3,h4⟩ := fourth S.deg e.symm b hm
  have hx := Star.count S (show Star G x y u r from ⟨e,a,hr,hn,h1,h2⟩)
  have hy := Star.count S (show Star G y x v s from ⟨e.symm,b,hs,hm,h3,h4⟩)
  rw [uniform S.vt x y,symmetricSide x y] at hx
  have := hh _ _ b
  refine ⟨by omega,?_⟩
  intro h i j hij
  have := hh _ _ hij
  omega

lemma forced (S : Frame G) (hc : c ∈ turn G x y u) (hh : High G x u)
    (hf : ∀ d ∈ turn G x y u, d 2 = c 2) :
    High G y (c 2) ∧ ∀ d ∈ turn G y x (c 2), d 2 = u := by
  obtain ⟨gc,h0,h1,h9⟩ := mt.mp hc
  have h := compareTurn S (x:=x) (y:=y) (v:=c 2) (by rw [← h0,← h1]; exact gc.step 0)
    (by rw [← h0,← h9]; exact (gc.step 9).symm) (by rw [← h1]; exact gc.step 1)
    (by rw [← h1,← h9]; exact gc.inj.ne (by decide))
    (by rw [← h0]; exact gc.inj.ne (by decide)) hh
  let A := turn G x y u
  let B := turn G y x (c 2)
  have sub : A.image rev ⊆ B := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨g,g0,g1,_⟩ := mt.mp ha
    exact mt.mpr ⟨g.rev,g1,g0,hf a ha⟩
  have eq : (A.image rev).card = A.card := by
    apply card_image_of_injOn
    intro a _ b _ he
    funext i
    simpa [rev] using congrFun he (1-i)
  have same := eq_of_subset_of_card_le sub (by rw [eq]; exact h.1)
  refine ⟨h.2 (by change A.card ≤ B.card; rw [← eq,same]),?_⟩
  intro d hd
  have : d ∈ A.image rev := same.symm ▸ (show d ∈ B from hd)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp this
  exact (mt.mp ha).2.2.2

def Split (G : SimpleGraph V) (x y u : V) :=
  ∃ a b : Ring10 V, a ∈ turn G x y u ∧ b ∈ turn G x y u ∧ a 2 ≠ b 2

lemma incompatible (S : Frame G) (h : Split G x y u) (h' : Split G x u y) : False := by
  obtain ⟨a,b,ha,hb,ab⟩ := h
  obtain ⟨c,d,hc,hd,cd⟩ := h'
  obtain ⟨ga,a0,a1,a9⟩ := mt.mp ha
  obtain ⟨gb,b0,b1,b9⟩ := mt.mp hb
  obtain ⟨gc,c0,c1,c9⟩ := mt.mp hc
  obtain ⟨gd,d0,d1,d9⟩ := mt.mp hd
  have ac : a 8 = c 2 ∨ a 2 = c 8 := S.ov _ _ ga.rev gc.flip.rev
    (a1.trans c9.symm) (a0.trans c0.symm) (a9.trans c1.symm)
  have ad : a 8 = d 2 ∨ a 2 = d 8 := S.ov _ _ ga.rev gd.flip.rev
    (a1.trans d9.symm) (a0.trans d0.symm) (a9.trans d1.symm)
  have bc : b 8 = c 2 ∨ b 2 = c 8 := S.ov _ _ gb.rev gc.flip.rev
    (b1.trans c9.symm) (b0.trans c0.symm) (b9.trans c1.symm)
  have bd : b 8 = d 2 ∨ b 2 = d 8 := S.ov _ _ gb.rev gd.flip.rev
    (b1.trans d9.symm) (b0.trans d0.symm) (b9.trans d1.symm)
  have ab' : a 8 = b 8 := (S.ov _ _ ga.rev gb.rev (a1.trans b1.symm)
    (a0.trans b0.symm) (a9.trans b9.symm)).resolve_right ab
  grind

def Opp (a b : Ring10 V) := a 0 = b 0 ∧ a 1 = b 1 ∧ a 9 ≠ b 9 ∧ a 2 ≠ b 2

def Block (G : SimpleGraph V) (x y : V) :=
  ∃ a : Ring10 V, Good G a ∧ a 0 = x ∧ a 1 = y ∧ ∀ b, Good G b → ¬ Opp a b

omit [Fintype V] [DecidableRel G.Adj] in
lemma Block.symm (h : Block G x y) : Block G y x := by
  obtain ⟨a,g,e,f,t⟩ := h
  exact ⟨rev a,g.rev,f,e,fun b gb o => t (rev b) gb.rev ⟨o.2.1,o.1,o.2.2.2,o.2.2.1⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Good.map (g : G ≃g G) (h : Good G a) : Good G (g ∘ a) :=
  ⟨g.injective.comp h.inj,fun i => g.map_rel_iff.mpr (h.step i)⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Block.map (g : G ≃g G) (h : Block G x y) : Block G (g x) (g y) := by
  obtain ⟨a,ha,rfl,rfl,t⟩ := h
  refine ⟨g ∘ a,ha.map g,rfl,rfl,?_⟩
  intro b gb o
  apply t _ (gb.map g.symm)
  rcases o with ⟨h0,h1,h9,h2⟩
  change g (a 0) = _ at h0
  change g (a 1) = _ at h1
  exact ⟨by simp [← h0], by simp [← h1],
    fun e => h9 (by simpa using congrArg g e),fun e => h2 (by simpa using congrArg g e)⟩

lemma oppLow (S : Frame G) (h : Good G a) (hl : Least G (a 0) (a 9)) :
    ∃ b, Good G b ∧ Opp a b := by
  obtain ⟨v,hv,h1,h2⟩ := fourth S.deg (h.step 9).symm (h.step 0)
    (h.inj.ne (by decide : (9:Fin 10) ≠ 1))
  have hs : Star G (a 0) (a 9) (a 1) v :=
    ⟨(h.step 9).symm,h.step 0,hv,h.inj.ne (by decide),h1,h2⟩
  obtain ⟨b,hb,ne⟩ := detour S.deg S.vt hs hl (c:=a) (mt.mpr ⟨h,rfl,rfl,rfl⟩)
  obtain ⟨g,h0,h1',h9⟩ := mt.mp hb
  exact ⟨b,g,h0.symm,h1'.symm,h9.symm ▸ hs.ne2,ne.symm⟩

lemma splitChoice (S : Frame G) (h : Split G x y u) (e : G.Adj y v) (ne : x ≠ v) :
    ∃ a ∈ turn G x y u, a 2 = v := by
  obtain ⟨a,b,ha,hb,ab⟩ := h
  obtain ⟨ga,a0,a1,_⟩ := mt.mp ha
  obtain ⟨gb,b0,b1,_⟩ := mt.mp hb
  have hx : G.Adj y x := by rw [← a0,← a1]; exact (ga.step 0).symm
  rcases three S.deg hx (v:=a 2) (w:=b 2)
    (by rw [← a1]; exact ga.step 1) (by rw [← b1]; exact gb.step 1) e
    (by rw [← a0]; exact ga.inj.ne (by decide))
    (by rw [← b0]; exact gb.inj.ne (by decide)) ab with h|h|h
  · exact (ne h.symm).elim
  · exact ⟨a,ha,h.symm⟩
  · exact ⟨b,hb,h.symm⟩


-- Through a maximal edge followed by a fixed spacer, some continuation
-- is maximal again. A forced continuation has the same incidence count.
lemma continueHigh (S : Frame G) (ha : Good G a) (h : High G (a 0) (a 1)) :
    ∃ d, Good G d ∧ a 0 = d 0 ∧ a 1 = d 1 ∧ a 2 = d 2 ∧ a 9 = d 9 ∧ High G (d 2) (d 3) := by
  by_cases h' : High G (a 2) (a 3)
  · exact ⟨a,ha,rfl,rfl,rfl,rfl,h'⟩
  have mem : shift a ∈ turn G (a 1) (a 2) (a 0) := mt.mpr ⟨ha.shift,rfl,rfl,rfl⟩
  have spl : Split G (a 1) (a 2) (a 0) := by
    by_contra ns
    apply h'
    exact (forced S mem h.symm (fun d hd => by
      by_contra ne; exact ns ⟨d,shift a,hd,mem,ne⟩)).1
  obtain ⟨v,e,nv,hv⟩ : ∃ v, G.Adj (a 2) v ∧ a 1 ≠ v ∧ High G (a 2) v := by
    obtain ⟨w,hw,mw⟩ := (extreme S _ (ha.step 2)).2
    by_cases eq : a 1 = w
    · rw [← eq] at mw
      obtain ⟨g,ge⟩ := S.vt (a 1) (a 2)
      have hn := g.injective.ne (ha.inj.ne (by decide : (0:Fin 10) ≠ 2))
      have aux (u) (hu : G.Adj (a 1) u) (hh : High G (a 1) u) :
          G.Adj (a 2) (g u) ∧ High G (a 2) (g u) :=
        ge ▸ (show G.Adj (g (a 1)) (g u) ∧ High G (g (a 1)) (g u)
          from ⟨g.map_rel_iff.mpr hu,hh.map g⟩)
      by_cases eq' : a 1 = g (a 0)
      · obtain ⟨he,hh⟩ := aux _ (ha.step 1) mw.symm
        exact ⟨_,he,eq'.symm ▸ hn,hh⟩
      obtain ⟨he,hh⟩ := aux _ (ha.step 0).symm h.symm
      exact ⟨_,he,eq',hh⟩
    exact ⟨_,hw,eq,mw⟩
  obtain ⟨b,hb,b2⟩ := splitChoice S spl e nv
  obtain ⟨gb,b0,b1,b9⟩ := mt.mp hb
  let d := turnAt b 9
  have gd : Good G d := gb.rot 9
  have h0 : a 0 = d 0 := b9.symm
  have h1 : a 1 = d 1 := b0.symm
  have h2 : a 2 = d 2 := b1.symm
  have hh : High G (d 2) (d 3) := by change High G (b 1) (b 2); rwa [b1,b2]
  exact ⟨d,gd,h0,h1,h2,(S.ov a d ha gd h0 h1 h2).resolve_left
    (fun h3 => h' (by rwa [h2,h3])),hh⟩

-- If an edge has an occurrence without an opposite, the turn on
-- that side branches through the edge and the unused side is minimal.
lemma Block.profile (S : Frame G) (h : Block G x y) (m : High G x y) :
    ∃ u v, Star G x y u v ∧ ¬Least G x u ∧ Least G x v ∧ Split G x y u := by
  obtain ⟨a,g,rfl,rfl,t⟩ := h
  have nu : ¬Least G (a 0) (a 9) := by
    intro l
    obtain ⟨b,hb,o⟩ := oppLow S g l
    exact t b hb o
  have ne : ¬Least G (a 0) (a 1) := fun l => nu fun i j hij =>
    (m _ _ (g.step 9).symm).trans (l i j hij)
  obtain ⟨v,hv,lv⟩ := (extreme S _ (g.step 0)).1
  have hv1 : a 1 ≠ v := fun e => ne (e.symm ▸ lv)
  have hv9 : a 9 ≠ v := fun e => nu (e.symm ▸ lv)
  refine ⟨a 9,v,⟨g.step 0,(g.step 9).symm,hv,g.inj.ne (by decide),hv1,hv9⟩,nu,lv,?_⟩
  obtain ⟨z,hz,h0,h2⟩ := fourth S.deg (g.step 0).symm (g.step 1)
    (g.inj.ne (by decide : (0:Fin 10) ≠ 2))
  obtain ⟨b,hb⟩ := highTurn S (g.step 0).symm hz h0 m.symm
  obtain ⟨gb,b0,b1,b9⟩ := mt.mp hb
  have eq : a 9 = b 2 := by
    by_contra n
    exact t _ gb.rev ⟨b1.symm,b0.symm,n,by change a 2 ≠ b 9; rwa [b9]⟩
  exact ⟨a,rev b,mt.mpr ⟨g,rfl,rfl,rfl⟩,mt.mpr ⟨gb.rev,b1,b0,eq.symm⟩,
    by change a 2 ≠ b 9; rwa [b9]⟩

lemma Block.splits (S : Frame G) (h : Block G x y) (m : High G x y)
    (e : G.Adj x u) (n : y ≠ u) (l : ¬ Least G x u) : Split G x y u := by
  obtain ⟨r,s,p,_,ls,spl⟩ := h.profile S m
  rcases three S.deg p.e p.f p.g e p.ne1 p.ne2 p.ne3 with h|rfl|rfl
  · exact (n h.symm).elim
  · exact spl
  · exact (l ls).elim

lemma Block.distinct (S : Frame G) (h : Block G x y) (m : High G x y)
    (e : G.Adj x u) (n : y ≠ u) (e' : G.Adj x v) (n' : y ≠ v) (ne : u ≠ v)
    (l : ¬Least G x u) : Least G x v := by
  obtain ⟨r,s,p,_,ls,_⟩ := h.profile S m
  have le := three S.deg e p.e e' p.g n.symm ne n'
  rcases le with eq|eq|eq
  · exact (l (eq ▸ ls)).elim
  · exact (p.ne2 eq.symm).elim
  · exact eq ▸ ls

-- Two marked edges at one vertex would branch on both sides of
-- the turn between them, violating the overlap condition.
def Mark (G : SimpleGraph V) (x y : V) := High G x y ∧ Block G x y

omit [DecidableRel G.Adj] in
lemma Mark.symm (h : Mark G x y) : Mark G y x := ⟨h.1.symm,h.2.symm⟩

lemma uniqueMark (S : Frame G) (h : Mark G x y) (h' : Mark G x u) : y = u := by
  obtain ⟨r,s,p,n,_,_⟩ := h.2.profile S h.1
  obtain ⟨r',s',p',n',_,_⟩ := h'.2.profile S h'.1
  by_contra ne
  have l : ¬Least G x y := fun l => n (fun i j hij => (h.1 _ _ p.f).trans (l i j hij))
  have l' : ¬Least G x u := fun l => n' (fun i j hij => (h'.1 _ _ p'.f).trans (l i j hij))
  exact incompatible S (h.2.splits S h.1 p'.e ne l') (h'.2.splits S h'.1 p.e (Ne.symm ne) l)

lemma markAt (S : Frame G) (h : Mark G x y) (z : V) :
    ∃ w, G.Adj z w ∧ Mark G z w := by
  obtain ⟨g,rfl⟩ := S.vt x z
  obtain ⟨_,_,p,_⟩ := h.2.profile S h.1
  exact ⟨g y,g.map_rel_iff.mpr p.e,h.1.map g,h.2.map g⟩

lemma Mark.alternate (S : Frame G) (h : Mark G x y) (hu : G.Adj x u) (nu : y ≠ u)
    (mu : High G x u) (hv : G.Adj x v) (nv : y ≠ v) (nuv : u ≠ v) : Least G x v := by
  obtain ⟨_,_,p,n,_,_⟩ := h.2.profile S h.1
  exact h.2.distinct S h.1 hu nu hv nv nuv (fun l => n fun i j hij =>
    (mu _ _ p.f).trans (l i j hij))

lemma Block.notBoth (S : Frame G) (h : Block G (a 0) (a 1)) (ga : Good G a)
    (l : Least G (a 0) (a 9)) : ¬Least G (a 1) (a 2) := by
  intro r
  obtain ⟨b,gb,b0,b1,no⟩ := h
  apply no a ga
  refine ⟨b0,b1,?_,?_⟩
  · intro eq
    obtain ⟨c,gc,o⟩ := oppLow S gb (by rwa [eq,b0])
    exact no _ gc o
  · intro eq
    obtain ⟨c,gc,o⟩ := oppLow S gb.rev (by change Least G (b 1) (b 2); rwa [eq,b1])
    exact no _ gc.rev ⟨o.2.1,o.1,o.2.2.2,o.2.2.1⟩

-- Always exit on a most-used edge. If some occurrence of that
-- edge has no opposite detour, approach it by a least-used edge.
def Ready (G : SimpleGraph V) (c : Ring10 V) :=
  Good G c ∧ High G (c 2) (c 3) ∧ (Block G (c 2) (c 3) → Least G (c 2) (c 1))

lemma advance (S : Frame G) (g : Good G a) (m : High G (a 0) (a 1))
    (l : Block G (a 0) (a 1) → Least G (a 0) (a 9)) :
    ∃ d, Ready G d ∧ Opp a d := by
  obtain ⟨b,gb,ob⟩ : ∃ b, Good G b ∧ Opp a b := by
    by_cases h : Block G (a 0) (a 1)
    · exact oppLow S g (l h)
    by_contra! n
    exact h ⟨a,g,rfl,rfl,n⟩
  obtain ⟨d,gd,b0,b1,b2,b9,md⟩ := continueHigh S gb (by rw [← ob.1,← ob.2.1]; exact m)
  have e0 := ob.1.trans b0
  have e1 := ob.2.1.trans b1
  have n2 : a 2 ≠ d 2 := fun e => ob.2.2.2 (e.trans b2.symm)
  refine ⟨d,⟨gd,md,?_⟩,e0,e1,fun e => ob.2.2.1 (e.trans b9.symm),n2⟩
  intro bl
  have h : Mark G (d 2) (d 3) := ⟨md,bl⟩
  obtain ⟨w,hw,mw⟩ := markAt S h (a 1)
  have nw : w ≠ d 2 := by
    intro eq
    rw [eq,e1] at mw
    exact gd.inj.ne (by decide : (1:Fin 10) ≠ 3) (uniqueMark S mw.symm h)
  apply Least.symm
  rw [← e1]
  have ad : G.Adj (a 1) (d 2) := by rw [e1]; exact gd.step 1
  have n : a 0 ≠ d 2 := by rw [e0]; exact gd.inj.ne (by decide)
  by_cases eq : w = a 0
  · rw [eq] at mw
    exact mw.2.distinct S m.symm (g.step 1) (g.inj.ne (by decide)) ad n n2
      (mw.2.symm.notBoth S g (l mw.2.symm))
  exact mw.alternate S (g.step 0).symm eq m.symm ad nw n

lemma start (S : Frame G) (g : Good G a) : ∃ c, Ready G c := by
  obtain ⟨y,hy,my⟩ := (extreme S _ (g.step 0)).2
  obtain ⟨v,hv,nv,lv⟩ : ∃ v, G.Adj (a 0) v ∧ y ≠ v ∧
      (Block G (a 0) y → Least G (a 0) v) := by
    by_cases h : Block G (a 0) y
    · obtain ⟨u,v,p,_,lv,_⟩ := h.profile S my
      exact ⟨v,p.g,p.ne2,fun _ => lv⟩
    by_cases e : y = a 1
    · exact ⟨a 9,(g.step 9).symm,by rw [e]; exact g.inj.ne (by decide),
        fun hh => (h hh).elim⟩
    exact ⟨a 1,g.step 0,e,fun hh => (h hh).elim⟩
  obtain ⟨b,hb⟩ := highTurn S hy hv nv my
  obtain ⟨gb,b0,b1,b9⟩ := mt.mp hb
  refine ⟨turnAt b 8,gb.rot 8,?_,?_⟩
  · change High G (b 0) (b 1)
    rwa [b0,b1]
  · change Block G (b 0) (b 1) → Least G (b 0) (b 9)
    rwa [b0,b1,b9]

lemma impossible (S : Frame G) (g : Good G a) : False := by
  let I := {c : Ring10 V // Ready G c}
  obtain ⟨c,hc⟩ := start S g
  have step (u : I) : ∃ v : I, Next u.val v.val := by
    obtain ⟨d,hd,o⟩ := advance S (u.property.1.rot 2) u.property.2.1 u.property.2.2
    exact ⟨⟨d,hd⟩,o.1,o.2.1,o.2.2.1,o.2.2.2⟩
  choose next' hn using step
  let f : ℕ → I := Nat.rec (motive:=fun _ => I) ⟨c,hc⟩ (fun _ x => next' x)
  exact noRow S.law (fun i => (f i).val) (fun i => (f i).property.1) (fun i => hn (f i))

lemma usedEverywhere (hd : ∀ x, G.degree x = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (ha : Good G a) (hb : Good G b) (h0 : a 0 = b 0)
    (h1 : a 1 ≠ b 1) (h9 : a 1 ≠ b 9) :
    ∀ x y, G.Adj x y → (side G x y).Nonempty := by
  have e : G.Adj (b 0) (a 1) := h0 ▸ ha.step 0
  intro x y he
  obtain ⟨g,hg⟩ := ht x (b 0)
  have adj : G.Adj (b 0) (g y) := hg ▸ g.map_rel_iff.mpr he
  have hh : (side G (b 0) (g y)).Nonempty := by
    rcases three hd e (hb.step 0) (hb.step 9).symm adj h1 h9
      (hb.inj.ne (by decide : (1:Fin 10) ≠ 9)) with h|h|h
    · exact ⟨a,ms.mpr ⟨ha,h0,h.symm⟩⟩
    · exact ⟨b,ms.mpr ⟨hb,rfl,h.symm⟩⟩
    · exact ⟨flip b,ms.mpr ⟨hb.flip,rfl,h.symm⟩⟩
  rw [← hg] at hh
  exact card_pos.mp (by rw [← side_map g x y]; exact card_pos.mpr hh)

lemma sameIfUnused (hd : ∀ x, G.degree x = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hu : ¬∀ x y, G.Adj x y → (side G x y).Nonempty)
    (ha : Good G a) (hb : Good G b) (hx : x ∈ Set.range a) (hy : x ∈ Set.range b) :
    Set.range a ⊆ Set.range b := by
  obtain ⟨i,rfl⟩ := hx
  have all (k : ℕ) : a (i+k) ∈ Set.range b := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      obtain ⟨j,hj⟩ := ih
      rw [Nat.cast_succ,← add_assoc]
      by_contra h
      apply hu
      exact usedEverywhere hd ht (ha.rot (i+k)) (hb.rot j)
        (by simpa [turnAt] using hj.symm) (fun e => h ⟨j+1,e.symm⟩) (fun e => h ⟨j+9,e.symm⟩)
  rintro _ ⟨j,rfl⟩
  simpa [add_comm i] using all (j-i).val

omit [Fintype V] [DecidableRel G.Adj] in
lemma goodCopy (C : (cycleGraph 10).Copy G) : Good G C := by
  exact ⟨C.injective, fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 10, (cycleGraph 10).Adj i (i+1)) i)⟩

def Good.copy (h : Good G a) : (cycleGraph 10).Copy G := by
  refine { toHom := { toFun := a, map_rel' := ?_ }, injective' := h.inj }
  intro i j e
  rcases (by decide : ∀ i j : Fin 10, (cycleGraph 10).Adj i j → i+1=j ∨ j+1=i)
    i j e with e|e
  · rw [← e]; exact h.step i
  · rw [← e]; exact (h.step j).symm

end Decagon

open Decagon

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro V G _ _ _ _ hd ht _ hodd h4 h6 h8 _ _ _ _ hover _ _ _ _ _ repeated
  obtain ⟨v,A,B,hA,hB,ne⟩ := repeated
  have ga := goodCopy A
  have gb := goodCopy B
  have used : ∀ x y, G.Adj x y → (side G x y).Nonempty := by
    by_contra no
    exact ne (Set.Subset.antisymm (sameIfUnused hd ht no ga gb hA hB)
      (sameIfUnused hd ht no gb ga hB hA))
  have girth : Girth G := by
    intro n hn hlt
    interval_cases n
    · exact hodd 1 (by decide)
    · exact h4
    · exact hodd 2 (by decide)
    · exact h6
    · exact hodd 3 (by decide)
    · exact h8
    · exact hodd 4 (by decide)
  by_contra no
  have law : Laws G := ⟨girth,hodd,fun k hk c => no ⟨k,hk,c⟩⟩
  have S : Frame G := ⟨law,hd,ht,used,fun _ _ ha hb => hover ha.copy hb.copy⟩
  exact impossible S ga
