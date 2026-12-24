import OMAStatements.S_mo_93997
import Mathlib

-- Problem: mo-93997
-- Credit: @mjkang-estrella
-- Known: https://arxiv.org/abs/2612.26006

/-!
A pattern that is avoidable over 6 letters and not over 5.

The cited paper constructs a formula (a finite set of fragments) of avoidability index 6: its Theorem 2
for `q = 6`, sections 2 to 5.3.  This file proves that result with smaller parameters.  The paper does not
state the version for a single pattern.  That step is added here: `K939.pat` joins the fragments into one
word, with a new variable after each fragment, and `pat1`, `pat2` and `rec_word` show that the
pattern is avoidable over 6 letters and not over 5.
-/

section
/-! Definitions. Words are infinite (`ℕ → α`, positions from 0) or finite (`List α`); variables are
natural numbers. -/

namespace K939

/-! ### Words, factors, occurrences of formulas -/

/-- `v` occurs in `w` at position `i`. -/
def FacAt {α : Type} (v : List α) (w : ℕ → α) (i : ℕ) : Prop :=
  ∀ j : Fin v.length, w (i + j) = v.get j

/-- `v` is a factor of `w` (for `α = Fin k` this is `IsFactor` by unfolding). -/
def IsFac {α : Type} (v : List α) (w : ℕ → α) : Prop := ∃ i, FacAt v w i

/-- `v` occurs infinitely often in `w`. -/
def Recurs {α : Type} (v : List α) (w : ℕ → α) : Prop := ∀ N, ∃ i, N ≤ i ∧ FacAt v w i

/-- `x` has two separated copies in the finite word `v`: `x t x` is a factor of `v` with `t ≠ []`. -/
def Sep {α : Type} (v x : List α) : Prop := ∃ t : List α, t ≠ [] ∧ (x ++ t ++ x).IsInfix v

/-- A nonempty word in which every letter has two separated copies. -/
def Good {α : Type} (v : List α) : Prop := v ≠ [] ∧ ∀ a ∈ v, Sep v [a]

/-- A formula is a list of fragments.  An occurrence in `w`: one nonerasing substitution
`f` under which every fragment image is a factor of `w`. -/
def Occurs {α : Type} (F : List (List ℕ)) (w : ℕ → α) : Prop :=
  ∃ f : ℕ → List α, (∀ P ∈ F, ∀ x ∈ P, f x ≠ []) ∧ ∀ P ∈ F, IsFac (P.flatMap f) w

/-- The pattern of a formula: fragment variables `x ↦ 2x`, fragments separated (and followed)
by fresh odd variables `2c+1`, `2c+3`, ... -/
def pat : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | P :: F, c => P.map (fun x => 2 * x) ++ (2 * c + 1) :: pat F (c + 1)

/-- `F^[m]`: every variable `x` becomes the word of `m` new variables `m x, ..., m x + m - 1`. -/
def Fm (m : ℕ) (F : List (List ℕ)) : List (List ℕ) :=
  F.map fun P => P.flatMap fun x => (List.range m).map fun j => m * x + j

/-- Disjoint blocks of length `m`, read as letters. -/
def blocks {α : Type} (m : ℕ) (y : ℕ → α) : ℕ → (Fin m → α) := fun i j => y (m * i + j)

/-! ### The formula `K_n` (section 2).  `G = 0`, `H = 1`, and for `i < n`:
`X_i = 4i+2`, `L_i = 4i+3`, `T_i = 4i+4`, `R_i = 4i+5`. -/

/-- the list `E`: `B = X_0 ... X_{n-1}` first, then `L_i T_i R_i` -/
def Elist (n : ℕ) : List (List ℕ) :=
  ((List.range n).map fun i => 4 * i + 2) :: (List.range n).map fun i => [4 * i + 3, 4 * i + 4, 4 * i + 5]

/-- `K_n = {X_i T_i X_i} ∪ {E G E H E : E ∈ E}` -/
def Kf (n : ℕ) : List (List ℕ) :=
  ((List.range n).map fun i => [4 * i + 2, 4 * i + 4, 4 * i + 2]) ++
    (Elist n).map fun E => E ++ 0 :: E ++ 1 :: E

/-! ### The avoiding word of section 4 (positions from 1 as in the paper; `wsec 0` is junk). -/

/-- the auxiliary word `b` (indexed from 0): blocks `2 bin_{r-1}(j mod M)` of length `r` -/
def bw (r M j : ℕ) : ℕ :=
  if j % r = 0 then 2 else (j / r % M) / 2 ^ (r - 1 - j % r) % 2

/-- letter codes: odd positions `3 (i mod 21) + b_j < 63`; even positions `64 + ...`
(`ν < g`: parity; `g ≤ ν < h`: exact value; `ν ≥ h`: parity in a second pair) -/
def wsec (g h r M i : ℕ) : ℕ :=
  if i % 2 = 1 then 3 * (i % 21) + bw r M ((i - 1) / 2)
  else if padicValNat 2 i < g then 64 + padicValNat 2 i % 2
  else if padicValNat 2 i < h then 66 + (padicValNat 2 i - g)
  else 66 + (h - g) + padicValNat 2 i % 2

/-! ### The encoding of section 5.3 over `q` letters.  Block `j` (positions `j m .. j m + m - 1`)
is `0^{s+1} (1 A_j) (1 D_{j,1}) ... (1 D_{j,ℓ}) (1 A_{j+1}) 1`, with `A_j = aC j` written with `s`
digits and `D_j = dC j` with `s ℓ` digits (base `q`, least significant digit first). -/

/-- block length `m = (ℓ+3)(s+1)+1` -/
def bm (s l : ℕ) : ℕ := (l + 3) * (s + 1) + 1

/-- digit `t` of `c` in base `q` -/
def dig (q c t : ℕ) : ℕ := c / q ^ t % q

/-- the encoded word (values are `< q` when `q ≥ 2`) -/
def encN (q s l : ℕ) (aC dC : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p % bm s l ≤ s then 0
  else if p % bm s l = bm s l - 1 then 1
  else if (p % bm s l - (s + 1)) % (s + 1) = 0 then 1
  else if (p % bm s l - (s + 1)) / (s + 1) = 0 then
    dig q (aC (p / bm s l)) ((p % bm s l - (s + 1)) % (s + 1) - 1)
  else if (p % bm s l - (s + 1)) / (s + 1) ≤ l then
    dig q (dC (p / bm s l))
      (((p % bm s l - (s + 1)) / (s + 1) - 1) * s + ((p % bm s l - (s + 1)) % (s + 1) - 1))
  else dig q (aC (p / bm s l + 1)) ((p % bm s l - (s + 1)) % (s + 1) - 1)

/-- Window property (Lemma 4): a window of length `m` determines its start modulo `m` and the
letter `src j` of the block `j = ⌈a/m⌉` whose start lies in it. -/
def Win {α β : Type} (m : ℕ) (y : ℕ → α) (src : ℕ → β) : Prop :=
  ∀ a a', (∀ j < m, y (a + j) = y (a' + j)) →
    a % m = a' % m ∧ src ((a + m - 1) / m) = src ((a' + m - 1) / m)

/-! ### The concrete instance: `q = 6`, `k = 5`, `s = 19`, `ℓ = 53`, `m = 1121`.
The parameters are functions of a variable `K` (later `K = 5^1121`): the kernel evaluates closed
natural-number terms eagerly and refuses `2^(2^(5^1121))`, so everything is proved for a variable `K`. -/

def s0 : ℕ := 19
def l0 : ℕ := 53
def m0 : ℕ := 1121
/-- `K = k^m` -/
def K0 : ℕ := 5 ^ 1121
def g0 (K : ℕ) : ℕ := 2 ^ (K + 2)
/-- `n = 2^(2^(K+2))` -/
def n0 (K : ℕ) : ℕ := 2 ^ g0 K
def r0 (K : ℕ) : ℕ := g0 K + 5
def M0 (K : ℕ) : ℕ := 8 * n0 K + 1
def h0 (K : ℕ) : ℕ := g0 K + K + 5

/-- the source word (0-based): `src0 K j = w_{j+1}` -/
def src0 (K j : ℕ) : ℕ := wsec (g0 K) (h0 K) (r0 K) (M0 K) (j + 1)

/-- `A`-codes: the odd letter, or the star `63` at even positions -/
def aC0 (K j : ℕ) : ℕ := if (j + 1) % 2 = 1 then src0 K j else 63

/-- `D`-codes: the letter at the even position among `j+1, j+2`, minus 64 -/
def dC0 (K j : ℕ) : ℕ := if (j + 1) % 2 = 0 then src0 K j - 64 else src0 K (j + 1) - 64

/-- the avoiding word over six letters -/
def y6 (K p : ℕ) : Fin 6 := ⟨encN 6 s0 l0 (aC0 K) (dC0 K) p % 6, Nat.mod_lt _ (by norm_num)⟩

/-- the pattern -/
def u0 (K : ℕ) : List ℕ := pat (Fm m0 (Kf (n0 K))) 0

end K939
end

section
/-! From formulas to one pattern and back; from blocks of length `m` to words of `m` variables. -/

namespace K939

namespace FA
/-! Factors at a position. -/

theorem iff {α : Type} {v : List α} {w : ℕ → α} {i : ℕ} :
    FacAt v w i ↔ ∀ j (h : j < v.length), w (i + j) = v[j] :=
  ⟨fun H j h => H ⟨j, h⟩, fun H j => H j.1 j.2⟩

theorem nil {α : Type} (w : ℕ → α) (i : ℕ) : FacAt ([] : List α) w i := fun j => j.elim0

theorem append {α : Type} {u v : List α} {w : ℕ → α} {i : ℕ} :
    FacAt (u ++ v) w i ↔ FacAt u w i ∧ FacAt v w (i + u.length) := by
  simp only [iff]
  constructor
  · intro H
    refine ⟨fun j h => ?_, fun j h => ?_⟩
    · rw [H j (by rw [List.length_append]; omega), List.getElem_append_left h]
    · have := H (u.length + j) (by rw [List.length_append]; omega)
      rw [← add_assoc] at this
      rw [this, List.getElem_append_right (by omega)]
      congr 1; omega
  · rintro ⟨H1, H2⟩ j h
    by_cases hj : j < u.length
    · rw [List.getElem_append_left hj, H1 j hj]
    · rw [List.length_append] at h
      rw [List.getElem_append_right (by omega), ← H2 (j - u.length) (by omega)]
      congr 1; omega

/-- the word read at `i .. i + n - 1` -/
theorem ofFn {α : Type} (w : ℕ → α) (i n : ℕ) :
    FacAt (List.ofFn fun j : Fin n => w (i + j)) w i := by
  rw [iff]; intro j h; simp

theorem isFac_infix {α : Type} {u v : List α} {w : ℕ → α} (h : u.IsInfix v) (H : IsFac v w) :
    IsFac u w := by
  obtain ⟨s, t, rfl⟩ := h
  obtain ⟨i, hi⟩ := H
  exact ⟨_, (append.1 (append.1 hi).1).2⟩
end FA

namespace PAT

theorem even_mem {F : List (List ℕ)} {P : List ℕ} {x : ℕ} (hP : P ∈ F) (hx : x ∈ P) (c : ℕ) :
    2 * x ∈ pat F c := by
  induction F generalizing c with
  | nil => simp at hP
  | cons Q F ih =>
    rw [pat, List.mem_append]
    rcases List.mem_cons.1 hP with rfl | h
    · exact Or.inl (List.mem_map_of_mem hx)
    · exact Or.inr (List.mem_cons_of_mem _ (ih h _))

theorem mem_pat {F : List (List ℕ)} {c z : ℕ} (h : z ∈ pat F c) :
    (∃ P ∈ F, ∃ x ∈ P, z = 2 * x) ∨ ∃ k, c ≤ k ∧ z = 2 * k + 1 := by
  induction F generalizing c with
  | nil => simp [pat] at h
  | cons Q F ih =>
    rw [pat, List.mem_append, List.mem_cons, List.mem_map] at h
    rcases h with ⟨x, hx, rfl⟩ | rfl | h
    · exact Or.inl ⟨Q, List.mem_cons_self, x, hx, rfl⟩
    · exact Or.inr ⟨c, le_rfl, rfl⟩
    · rcases ih h with ⟨P, hP, x, hx, e⟩ | ⟨k, hk, e⟩
      · exact Or.inl ⟨P, List.mem_cons_of_mem _ hP, x, hx, e⟩
      · exact Or.inr ⟨k, by omega, e⟩

theorem frag_infix {α : Type} {F : List (List ℕ)} {P : List ℕ} (hP : P ∈ F) (c : ℕ)
    (h : ℕ → List α) : (P.flatMap fun x => h (2 * x)).IsInfix ((pat F c).flatMap h) := by
  induction F generalizing c with
  | nil => simp at hP
  | cons Q F ih =>
    rw [pat, List.flatMap_append, List.flatMap_map, List.flatMap_cons]
    rcases List.mem_cons.1 hP with rfl | hP
    · exact (List.prefix_append _ _).isInfix
    · exact (ih hP (c + 1)).trans
        ((List.suffix_append _ _).trans (List.suffix_append _ _)).isInfix

/-- the substitution: `f` on fragment variables, `g` on separators -/
def mk {α : Type} (f g : ℕ → List α) (z : ℕ) : List α := if z % 2 = 0 then f (z / 2) else g (z / 2)

theorem mk_even {α : Type} (f g : ℕ → List α) (x : ℕ) : mk f g (2 * x) = f x := by
  rw [mk, if_pos (by omega)]; congr 1; omega

theorem mk_odd {α : Type} (f g : ℕ → List α) (k : ℕ) : mk f g (2 * k + 1) = g k := by
  rw [mk, if_neg (by omega)]; congr 1; omega

/-- the fragments are placed one after another, each one letter or more after the previous one -/
theorem place {α : Type} (f : ℕ → List α) (w : ℕ → α) (F : List (List ℕ))
    (hF : ∀ P ∈ F, Recurs (P.flatMap f) w) (c N : ℕ) :
    ∃ g : ℕ → List α, (∀ k, g k ≠ []) ∧ ∃ i, N ≤ i ∧ FacAt ((pat F c).flatMap (mk f g)) w i := by
  induction F generalizing c N with
  | nil => exact ⟨fun _ => [w 0], fun _ => by simp, N, le_rfl, FA.nil _ _⟩
  | cons Q F ih =>
    obtain ⟨i, hi, hQ⟩ := hF Q List.mem_cons_self N
    obtain ⟨g, hg, i', hi', H⟩ := ih (fun P hP => hF P (List.mem_cons_of_mem _ hP)) (c + 1)
      (i + (Q.flatMap f).length + 1)
    set a := i + (Q.flatMap f).length with ha
    let gap : List α := List.ofFn fun j : Fin (i' - a) => w (a + j)
    have hgl : gap.length = i' - a := List.length_ofFn
    refine ⟨Function.update g c gap, fun k => ?_, i, hi, ?_⟩
    · by_cases hk : k = c
      · subst hk
        rw [Function.update_self, ← List.length_pos_iff, hgl]; omega
      · rw [Function.update_of_ne hk]; exact hg k
    have e1 : ((Q.map fun x => 2 * x).flatMap (mk f (Function.update g c gap))) = Q.flatMap f := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun x _ => mk_even _ _ _
    have e2 : (pat F (c + 1)).flatMap (mk f (Function.update g c gap)) =
        (pat F (c + 1)).flatMap (mk f g) := by
      refine List.flatMap_congr fun z hz => ?_
      rcases mem_pat hz with ⟨P, _, x, _, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [mk_even, mk_even]
      · rw [mk_odd, mk_odd, Function.update_of_ne (by omega)]
    rw [pat, List.flatMap_append, List.flatMap_cons, e1, e2, mk_odd, Function.update_self,
      FA.append, FA.append]
    refine ⟨hQ, FA.ofFn w a _, ?_⟩
    rw [hgl, ← ha, show a + (i' - a) = i' by omega]
    exact H
end PAT

/-- an occurrence of the pattern gives one of the formula -/
theorem pat1 {α : Type} (F : List (List ℕ)) (w : ℕ → α) (h : ℕ → List α)
    (hne : ∀ x ∈ pat F 0, h x ≠ []) (hf : IsFac ((pat F 0).flatMap h) w) : Occurs F w :=
  ⟨fun x => h (2 * x), fun _ hP _ hx => hne _ (PAT.even_mem hP hx 0),
    fun _ hP => FA.isFac_infix (PAT.frag_infix hP 0 h) hf⟩

/-- an occurrence of the formula in a word all of whose factors recur in `w` gives an occurrence
of the pattern in `w` (fragments in successive separated copies of a prefix) -/
theorem pat2 {α : Type} (F : List (List ℕ)) (y w : ℕ → α) (hy : Occurs F y)
    (hr : ∀ v, IsFac v y → Recurs v w) :
    ∃ h : ℕ → List α, (∀ x ∈ pat F 0, h x ≠ []) ∧ IsFac ((pat F 0).flatMap h) w := by
  obtain ⟨f, hf, H⟩ := hy
  obtain ⟨g, hg, i, _, hi⟩ := PAT.place f w F (fun P hP => hr _ (H P hP)) 0 0
  refine ⟨PAT.mk f g, fun z hz => ?_, i, hi⟩
  rcases PAT.mem_pat hz with ⟨P, hP, x, hx, rfl⟩ | ⟨k, _, rfl⟩
  · rw [PAT.mk_even]; exact hf P hP x hx
  · rw [PAT.mk_odd]; exact hg k

namespace BLOCK

/-- the word spelled by a list of blocks -/
def ex {α : Type} {m : ℕ} (v : List (Fin m → α)) : List α := v.flatMap fun b => List.ofFn b

theorem ex_length {α : Type} {m : ℕ} (v : List (Fin m → α)) : (ex v).length = m * v.length := by
  induction v with
  | nil => simp [ex]
  | cons b v ih =>
    rw [ex, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons]
    rw [ex] at ih
    rw [ih]; ring

theorem facAt {α : Type} {m : ℕ} {y : ℕ → α} (v : List (Fin m → α)) (i : ℕ)
    (h : FacAt v (blocks m y) i) : FacAt (ex v) y (m * i) := by
  induction v generalizing i with
  | nil => exact FA.nil _ _
  | cons b v ih =>
    rw [show b :: v = [b] ++ v from rfl, FA.append] at h
    rw [ex, List.flatMap_cons, FA.append]
    have hb : b = fun j : Fin m => y (m * i + j) := (h.1 ⟨0, by simp⟩).symm
    refine ⟨?_, ?_⟩
    · rw [hb]; exact FA.ofFn y (m * i) m
    · rw [List.length_ofFn, ← Nat.mul_succ]
      exact ih (i + 1) h.2

/-- piece `j` of a word cut into `m - 1` single letters and the rest -/
def pc {α : Type} (m : ℕ) (L : List α) (j : ℕ) : List α :=
  if j + 1 < m then (L.drop j).take 1 else L.drop j

theorem singles {α : Type} (L : List α) (t : ℕ) :
    ((List.range t).flatMap fun j => (L.drop j).take 1) = L.take t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.range_succ, List.flatMap_append, ih, List.take_add]; simp

theorem pieces {α : Type} (m : ℕ) (hm : 0 < m) (L : List α) :
    (List.range m).flatMap (pc m L) = L := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have e : (List.range t).flatMap (pc (t + 1) L) =
      (List.range t).flatMap fun j => (L.drop j).take 1 :=
    List.flatMap_congr fun j hj => by
      rw [pc, if_pos (by have := List.mem_range.1 hj; omega)]
  rw [List.range_succ, List.flatMap_append, e, singles, List.flatMap_singleton, pc,
    if_neg (by omega), List.take_append_drop]

theorem pc_ne {α : Type} {m : ℕ} {L : List α} {j : ℕ} (hj : j < L.length) : pc m L j ≠ [] := by
  rw [← List.length_pos_iff, pc]
  split_ifs
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_drop]; omega
end BLOCK

theorem block_occ {α : Type} (F : List (List ℕ)) (m : ℕ) (hm : 0 < m) (y : ℕ → α)
    (h : Occurs F (blocks m y)) : Occurs (Fm m F) y := by
  obtain ⟨f, hf, H⟩ := h
  let e : ℕ → List α := fun z => BLOCK.pc m (BLOCK.ex (f (z / m))) (z % m)
  have he : ∀ x j, j < m → e (m * x + j) = BLOCK.pc m (BLOCK.ex (f x)) j := by
    intro x j hj
    have h1 : (m * x + j) / m = x := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero]
    have h2 : (m * x + j) % m = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [e, h1, h2]
  refine ⟨e, ?_, ?_⟩
  · intro Q hQ z hz
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
    have hj := List.mem_range.1 hj
    rw [he x j hj]
    refine BLOCK.pc_ne ?_
    rw [BLOCK.ex_length]
    have : 0 < (f x).length := List.length_pos_iff.2 (hf P hP x hx)
    nlinarith
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨i, hi⟩ := H P hP
    have key : (P.flatMap fun x => (List.range m).map fun j => m * x + j).flatMap e =
        BLOCK.ex (P.flatMap f) := by
      rw [BLOCK.ex, List.flatMap_assoc, List.flatMap_assoc]
      refine List.flatMap_congr fun x _ => ?_
      rw [List.flatMap_map]
      refine Eq.trans (List.flatMap_congr fun j hj => he x j (List.mem_range.1 hj)) ?_
      exact BLOCK.pieces m hm _
    rw [key]
    exact ⟨_, BLOCK.facAt _ i hi⟩

end K939
end

section
/-! A word all of whose factors recur; Lemma 1 of the paper. -/

namespace K939

namespace REC

theorem infix_recurs {α : Type} {u v : List α} {w : ℕ → α} (h : u.IsInfix v) (H : Recurs v w) :
    Recurs u w := by
  obtain ⟨s, t, rfl⟩ := h
  intro N
  obtain ⟨i, hi, hv⟩ := H N
  exact ⟨i + s.length, by omega, (FA.append.1 (FA.append.1 hv).1).2⟩

theorem nil {α : Type} (w : ℕ → α) : Recurs ([] : List α) w := fun N => ⟨N, le_rfl, FA.nil _ _⟩

/-- a recurring word can be extended by one letter -/
theorem step {α : Type} [Finite α] {w : ℕ → α} {v : List α} (H : Recurs v w) :
    ∃ a, Recurs (v ++ [a]) w := by
  by_contra hc
  have h1 : ∀ a, ∃ N, ∀ i, N ≤ i → ¬ FacAt (v ++ [a]) w i := by
    intro a
    by_contra h
    refine hc ⟨a, fun N => ?_⟩
    by_contra h'
    exact h ⟨N, fun i hi hf => h' ⟨i, hi, hf⟩⟩
  choose N hN using h1
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  obtain ⟨i, hi, hv⟩ := H M
  refine hN (w (i + v.length)) i ((hM ⟨_, rfl⟩).trans hi) (FA.append.2 ⟨hv, FA.iff.2 ?_⟩)
  intro j hj
  have : j = 0 := by simpa using hj
  subst this
  simp

/-- growing recurring prefixes -/
noncomputable def pre {α : Type} [Finite α] (w : ℕ → α) : ℕ → {v : List α // Recurs v w}
  | 0 => ⟨[], nil w⟩
  | n + 1 => ⟨(pre w n).1 ++ [(step (pre w n).2).choose], (step (pre w n).2).choose_spec⟩

theorem pre_length {α : Type} [Finite α] (w : ℕ → α) (n : ℕ) : (pre w n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre, List.length_append, ih]; rfl

/-- the limit word -/
noncomputable def lim {α : Type} [Finite α] (w : ℕ → α) (n : ℕ) : α :=
  (step (pre w n).2).choose

theorem pre_fac {α : Type} [Finite α] (w : ℕ → α) (n : ℕ) : FacAt (pre w n).1 (lim w) 0 := by
  induction n with
  | zero => exact FA.nil _ _
  | succ n ih =>
    rw [pre]
    refine FA.append.2 ⟨ih, FA.iff.2 fun j hj => ?_⟩
    have : j = 0 := by simpa using hj
    subst this
    rw [pre_length]
    simp [lim]
end REC

theorem rec_word {α : Type} [Finite α] (w : ℕ → α) :
    ∃ y : ℕ → α, ∀ v, IsFac v y → Recurs v w := by
  refine ⟨REC.lim w, ?_⟩
  rintro v ⟨i, hv⟩
  have hp := FA.iff.1 (REC.pre_fac w (i + v.length))
  have hl := REC.pre_length w (i + v.length)
  refine REC.infix_recurs ?_ (REC.pre w (i + v.length)).2
  have : v = (REC.pre w (i + v.length)).1.drop i := by
    refine List.ext_getElem (by rw [List.length_drop, hl]; omega) fun j h1 h2 => ?_
    rw [List.getElem_drop, ← hp, ← FA.iff.1 hv j h1, zero_add]
  have h2 := (List.drop_suffix i (REC.pre w (i + v.length)).1).isInfix
  rwa [← this] at h2

namespace LEM1

/-- the substitution of Lemma 1 -/
def sub {β : Type} (G H : List β) (X L T R : ℕ → List β) (z : ℕ) : List β :=
  if z = 0 then G else if z = 1 then H else if z % 4 = 2 then X ((z - 2) / 4)
  else if z % 4 = 3 then L ((z - 2) / 4) else if z % 4 = 0 then T ((z - 2) / 4)
  else R ((z - 2) / 4)

variable {β : Type} (G H : List β) (X L T R : ℕ → List β) (i : ℕ)

theorem sX : sub G H X L T R (4 * i + 2) = X i := by
  rw [sub, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
theorem sL : sub G H X L T R (4 * i + 3) = L i := by
  rw [sub, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega
theorem sT : sub G H X L T R (4 * i + 4) = T i := by
  rw [sub, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  congr 1; omega
theorem sR : sub G H X L T R (4 * i + 5) = R i := by
  rw [sub, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  congr 1; omega

/-- three separated copies of a recurring word -/
theorem three {w : ℕ → β} {U : List β} (hU : Recurs U w) :
    ∃ G H : List β, G ≠ [] ∧ H ≠ [] ∧ IsFac (U ++ G ++ U ++ H ++ U) w := by
  obtain ⟨a, _, ha⟩ := hU 0
  obtain ⟨b, hb, hb'⟩ := hU (a + U.length + 1)
  obtain ⟨c, hc, hc'⟩ := hU (b + U.length + 1)
  refine ⟨List.ofFn fun j : Fin (b - (a + U.length)) => w (a + U.length + j),
    List.ofFn fun j : Fin (c - (b + U.length)) => w (b + U.length + j), ?_, ?_, a, ?_⟩
  · rw [← List.length_pos_iff, List.length_ofFn]; omega
  · rw [← List.length_pos_iff, List.length_ofFn]; omega
  · simp only [FA.append, List.length_append, List.length_ofFn]
    have e1 : a + (U.length + (b - (a + U.length))) = b := by omega
    have e2 : a + (U.length + (b - (a + U.length)) + U.length) = b + U.length := by omega
    have e3 : a + (U.length + (b - (a + U.length)) + U.length + (c - (b + U.length))) = c := by
      omega
    rw [e1, e2, e3]
    exact ⟨⟨⟨⟨ha, FA.ofFn w _ _⟩, hb'⟩, FA.ofFn w _ _⟩, hc'⟩
end LEM1

/-- Lemma 1 -/
theorem lem1 {β : Type} (n : ℕ) (w : ℕ → β) (U : List β) (hU : Recurs U w)
    (parts : List (List β)) (hp : parts.flatten = U) (hl : parts.length = n)
    (hs : ∀ x ∈ parts, x ≠ [] ∧ Sep U x) : Occurs (Kf n) w := by
  obtain ⟨G, H, hG, hH, h3⟩ := LEM1.three hU
  let X : ℕ → List β := fun i => parts.getD i []
  have hX : ∀ i, i < n → X i ∈ parts := fun i hi => by
    simp only [X]
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h : ∀ i, ∃ L T R : List β, i < n → L ≠ [] ∧ T ≠ [] ∧ R ≠ [] ∧ L ++ T ++ R = U ∧
      (X i ++ T ++ X i).IsInfix U := by
    intro i
    by_cases hi : i < n
    · obtain ⟨h0, t, ht, hx⟩ := hs _ (hX i hi)
      obtain ⟨s, e, he⟩ := id hx
      refine ⟨s ++ X i, t, X i ++ e, fun _ => ⟨by simp [h0], ht, by simp [h0], ?_, hx⟩⟩
      rw [← he]; simp only [List.append_assoc]
    · exact ⟨[], [], [], fun h => absurd h hi⟩
  choose L T R hLTR using h
  let f := LEM1.sub G H X L T R
  have fX : ∀ i, f (4 * i + 2) = X i := LEM1.sX G H X L T R
  have fL : ∀ i, f (4 * i + 3) = L i := LEM1.sL G H X L T R
  have fT : ∀ i, f (4 * i + 4) = T i := LEM1.sT G H X L T R
  have fR : ∀ i, f (4 * i + 5) = R i := LEM1.sR G H X L T R
  have f0 : f 0 = G := rfl
  have f1 : f 1 = H := rfl
  have hB : ((List.range n).map fun i => 4 * i + 2).flatMap f = U := by
    rw [List.flatMap_map, List.flatMap_congr fun i _ => fX i, ← hp, List.flatMap_def]
    congr 1
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, X]
    exact List.getD_eq_getElem _ _ h2
  have hE : ∀ E ∈ Elist n, (∀ x ∈ E, f x ≠ []) ∧ E.flatMap f = U := by
    intro E hE
    rcases List.mem_cons.1 hE with rfl | hE
    · refine ⟨fun x hx => ?_, hB⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [fX]; exact (hs _ (hX i (List.mem_range.1 hi))).1
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hE
      obtain ⟨a, b, c, d, _⟩ := hLTR i (List.mem_range.1 hi)
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [fL]; exact a
        · rw [fT]; exact b
        · rw [fR]; exact c
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fL, fT, fR]
        rw [← d, List.append_assoc]
  refine ⟨f, fun P hP => ?_, fun P hP => ?_⟩ <;>
    rcases List.mem_append.1 hP with hP | hP <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
  · have hi := List.mem_range.1 hi
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [fX]; exact (hs _ (hX i hi)).1
    · rw [fT]; exact (hLTR i hi).2.1
    · rw [fX]; exact (hs _ (hX i hi)).1
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (hx | rfl | hx) | rfl | hx
    · exact (hE i hi).1 x hx
    · exact hG
    · exact (hE i hi).1 x hx
    · exact hH
    · exact (hE i hi).1 x hx
  · have hi := List.mem_range.1 hi
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fX, fT]
    obtain ⟨p, _, hp⟩ := hU 0
    rw [← List.append_assoc]
    exact FA.isFac_infix (hLTR i hi).2.2.2.2 ⟨p, hp⟩
  · simp only [List.flatMap_append, List.flatMap_cons, (hE i hi).2, f0, f1]
    simpa only [List.append_assoc] using h3

end K939
end

section
/-! Lemma 2 of the paper: partitions into few pieces with separated copies. -/

namespace K939.Lem2

theorem sep_mono {β : Type} {u v x : List β} (h : Sep u x) (hu : u.IsInfix v) : Sep v x := by
  obtain ⟨t, ht, hi⟩ := h
  exact ⟨t, ht, hi.trans hu⟩

/-- a letter without separated copies occurs once, or twice adjacently -/
theorem dec {β : Type} (a : β) : ∀ v : List β, a ∈ v → ¬ Sep v [a] →
    ∃ L c R, v = L ++ c ++ R ∧ a ∉ L ∧ a ∉ R ∧ (c = [a] ∨ c = [a, a]) := by
  intro v
  induction v with
  | nil => intro h; simp at h
  | cons b v ih =>
    intro hm hs
    by_cases hb : b = a
    · subst hb
      by_cases hv : b ∈ v
      · cases v with
        | nil => simp at hv
        | cons b' v'' =>
          by_cases hb' : b' = b
          · subst hb'
            by_cases h3 : b' ∈ v''
            · exfalso
              obtain ⟨P, Q, rfl⟩ := List.append_of_mem h3
              apply hs
              exact ⟨b' :: P, by simp, [], Q, by simp⟩
            · exact ⟨[], [b', b'], v'', by simp, by simp, h3, Or.inr rfl⟩
          · exfalso
            have h3 : b ∈ v'' := by
              rcases List.mem_cons.1 hv with h | h
              · exact absurd h.symm hb'
              · exact h
            obtain ⟨P, Q, rfl⟩ := List.append_of_mem h3
            apply hs
            exact ⟨b' :: P, by simp, [], Q, by simp⟩
      · exact ⟨[], [b], v, by simp, by simp, hv, Or.inl rfl⟩
    · have hm' : a ∈ v := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm hb
        · exact h
      have hs' : ¬ Sep v [a] := fun h => hs (sep_mono h (List.infix_cons (List.infix_refl v)))
      obtain ⟨L, c, R, rfl, hL, hR, hc⟩ := ih hm' hs'
      refine ⟨b :: L, c, R, by simp, ?_, hR, hc⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb h.symm, hL⟩

/-- cutting into blocks of length `r` and a short tail -/
theorem chunk {β : Type} (r : ℕ) (hr : 0 < r) : ∀ N (v : List β), v.length = N →
    ∃ (bl : List (List β)) (tl : List β), v = bl.flatten ++ tl ∧ (∀ b ∈ bl, b.length = r) ∧ tl.length < r ∧
      r * bl.length + tl.length = v.length := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v hN
    by_cases hv : v.length < r
    · exact ⟨[], v, by simp, by simp, hv, by simp⟩
    · push Not at hv
      obtain ⟨bl, tl, h1, h2, h3, h4⟩ :=
        ih (v.drop r).length (by rw [List.length_drop]; omega) (v.drop r) rfl
      refine ⟨v.take r :: bl, tl, ?_, ?_, h3, ?_⟩
      · rw [List.flatten_cons, List.append_assoc, ← h1, List.take_append_drop]
      · intro b hb
        rcases List.mem_cons.1 hb with h | h
        · rw [h, List.length_take]; omega
        · exact h2 b h
      · rw [List.length_cons, mul_add, mul_one]
        simp only [List.length_drop] at h4
        omega

theorem split_count {β : Type} [BEq β] [LawfulBEq β] (x : β) (c : ℕ) :
    ∀ l : List β, c + 1 ≤ l.count x → ∃ P Q, l = P ++ x :: Q ∧ c ≤ Q.count x := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons y l ih =>
    intro h
    by_cases hy : y = x
    · subst hy
      refine ⟨[], l, by simp, ?_⟩
      rw [List.count_cons_self] at h
      omega
    · rw [List.count_cons_of_ne hy] at h
      obtain ⟨P, Q, rfl, hQ⟩ := ih h
      exact ⟨y :: P, Q, by simp, hQ⟩

/-- a block occurring three times has separated copies -/
theorem sep_of_count {β : Type} [BEq (List β)] [LawfulBEq (List β)] (x : List β) (hx : x ≠ [])
    (bl : List (List β)) (h : 3 ≤ bl.count x) : Sep bl.flatten x := by
  obtain ⟨P, Q, rfl, hQ⟩ := split_count x 2 bl h
  obtain ⟨Q1, Q2, rfl, hQ2⟩ := split_count x 1 Q hQ
  obtain ⟨Q3, Q4, rfl, -⟩ := split_count x 0 Q2 hQ2
  refine ⟨Q1.flatten ++ x ++ Q3.flatten, by simp [hx], P.flatten, Q4.flatten, ?_⟩
  simp [List.flatten_append, List.append_assoc]

theorem len_le_two_card {γ : Type} [DecidableEq γ] (l : List γ) (h : ∀ x ∈ l, l.count x ≤ 2) :
    l.length ≤ 2 * l.toFinset.card := by
  rw [← List.sum_toFinset_count_eq_length]
  calc ∑ a ∈ l.toFinset, l.count a ≤ ∑ _a ∈ l.toFinset, 2 :=
        Finset.sum_le_sum fun a ha => h a (List.mem_toFinset.1 ha)
    _ = 2 * l.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem words_card {β : Type} [DecidableEq β] (S : Finset β) : ∀ (r : ℕ) (T : Finset (List β)),
    (∀ l ∈ T, l.length = r ∧ ∀ a ∈ l, a ∈ S) → T.card ≤ S.card ^ r := by
  intro r
  induction r with
  | zero =>
    intro T h
    rw [pow_zero]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    have h1 := (h a ha).1
    have h2 := (h b hb).1
    rw [List.length_eq_zero_iff] at h1 h2
    rw [h1, h2]
  | succ r ih =>
    intro T h
    have hT' := ih (T.image List.tail) (by
      intro l hl
      obtain ⟨l0, hl0, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨h1, h2⟩ := h l0 hl0
      exact ⟨by rw [List.length_tail, h1]; rfl, fun a ha => h2 a (List.mem_of_mem_tail ha)⟩)
    calc T.card ≤ ((S.image some) ×ˢ (T.image List.tail)).card := by
          refine Finset.card_le_card_of_injOn (fun l => (l.head?, l.tail)) ?_ ?_
          · intro l hl
            obtain ⟨h1, h2⟩ := h l hl
            cases l with
            | nil => simp at h1
            | cons a l =>
              simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_image,
                List.head?_cons, Option.some.injEq, List.tail_cons]
              exact ⟨⟨a, h2 a (by simp), rfl⟩, ⟨a :: l, hl, rfl⟩⟩
          · intro l1 hl1 l2 hl2 he
            have e1 := (h l1 hl1).1
            have e2 := (h l2 hl2).1
            cases l1 with
            | nil => simp at e1
            | cons a1 l1 =>
              cases l2 with
              | nil => simp at e2
              | cons a2 l2 =>
                simp only [List.head?_cons, List.tail_cons, Prod.mk.injEq, Option.some.injEq] at he
                rw [he.1, he.2]
      _ ≤ S.card * S.card ^ r := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul Finset.card_image_le hT'
      _ = S.card ^ (r + 1) := by ring

theorem cnt_sub {γ : Type} [BEq γ] (x : γ) {l1 l2 : List γ} (h : l1.Sublist l2) :
    l1.count x ≤ l2.count x := h.count_le x

theorem flat_single {β : Type} (l : List β) : (l.map fun a => [a]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- the case `|v| < n`: blocks of length `r` occurring three times are kept, the rest is split -/
theorem small_case {β : Type} [DecidableEq β] (S : Finset β) (r : ℕ) (hr : 0 < r) (v : List β)
    (hv : ∀ a ∈ v, a ∈ S) :
    ∃ parts : List (List β), parts.flatten = v ∧
      (∀ x ∈ parts, x ≠ [] ∧ (x.length = 1 ∨ Sep v x)) ∧
      r * parts.length ≤ v.length + 2 * (r * r) * S.card ^ r + r * r := by
  obtain ⟨bl, tl, hv1, hbl, htl, hlen⟩ := chunk r hr _ v rfl
  let p : List β → Bool := fun b => decide (3 ≤ @List.count _ instBEqOfDecidableEq b bl)
  let f : List β → List (List β) := fun b => if p b then [b] else b.map fun a => [a]
  have hf1 : ∀ b, (f b).flatten = b := by
    intro b
    simp only [f]
    split
    · simp
    · exact flat_single b
  have hflat : ∀ l : List (List β), (l.flatMap f).flatten = l.flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.flatMap_cons, List.flatten_append, ih, hf1, List.flatten_cons]
  have hinf : bl.flatten.IsInfix v := by
    rw [hv1]
    exact (List.prefix_append _ _).isInfix
  refine ⟨bl.flatMap f ++ tl.map (fun a => [a]), ?_, ?_, ?_⟩
  · rw [List.flatten_append, hflat, flat_single, hv1]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx
      simp only [f] at hxb
      split at hxb
      · rename_i hpb
        have hxe : x = b := List.mem_singleton.1 hxb
        subst hxe
        have hne : x ≠ [] := by
          intro h
          have h' := hbl x hb
          rw [h] at h'
          simp at h'
          omega
        refine ⟨hne, Or.inr (sep_mono (@sep_of_count β instBEqOfDecidableEq _ x hne bl ?_) hinf)⟩
        simpa [p] using hpb
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hxb
        exact ⟨by simp, Or.inl rfl⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨by simp, Or.inl rfl⟩
  · have key : ∀ l : List (List β), (∀ b ∈ l, b.length = r) →
        (l.flatMap f).length + (l.filter fun b => !p b).length =
          l.length + r * (l.filter fun b => !p b).length := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro h
        have hb := h b (by simp)
        have ih' := ih fun c hc => h c (by simp [hc])
        rw [List.flatMap_cons, List.length_append, List.filter_cons]
        by_cases hpb : p b = true
        · have e1 : (f b).length = 1 := by simp [f, hpb]
          simp only [hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, e1]
          omega
        · have e1 : (f b).length = r := by simp [f, hpb, hb]
          simp only [hpb, Bool.not_false, ↓reduceIte, List.length_cons, e1]
          rw [mul_add, mul_one]
          omega
    have hk := key bl hbl
    set l' := bl.filter fun b => !p b with hl'
    have hsp1 : l'.length ≤ 2 * l'.toFinset.card := by
      refine len_le_two_card l' fun x hx => ?_
      have h1 : @List.count _ instBEqOfDecidableEq x l' ≤ @List.count _ instBEqOfDecidableEq x bl :=
        @cnt_sub _ instBEqOfDecidableEq x _ _ List.filter_sublist
      have h2 : ¬ 3 ≤ @List.count _ instBEqOfDecidableEq x bl := by
        have := (List.mem_filter.1 hx).2
        simpa [p] using this
      omega
    have hsp2 : l'.toFinset.card ≤ S.card ^ r := by
      refine words_card S r _ fun l hl => ?_
      have hlb : l ∈ bl := (List.mem_filter.1 (List.mem_toFinset.1 hl)).1
      refine ⟨hbl l hlb, fun a ha => hv a ?_⟩
      rw [hv1]
      exact List.mem_append_left _ (List.mem_flatten.2 ⟨l, hlb, ha⟩)
    rw [List.length_append, List.length_map]
    have h1 : r * ((bl.flatMap f).length + l'.length) = r * (bl.length + r * l'.length) := by
      rw [hk]
    have h2 : r * r * l'.length ≤ r * r * (2 * S.card ^ r) :=
      Nat.mul_le_mul_left _ (hsp1.trans (Nat.mul_le_mul_left _ hsp2))
    have h3 : r * tl.length ≤ r * r := Nat.mul_le_mul_left _ htl.le
    nlinarith [h1, h2, h3, hlen]

theorem two_mul_le (k : ℕ) : 2 * 2 ^ k ≤ 2 ^ (2 ^ k) := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self

/-- the arithmetic of the case `|v| < n` -/
theorem bound (k j n P V J c : ℕ) (hjk : j + 1 ≤ k) (hc : c ≤ j + 1)
    (hJ : J = c ^ 2 ^ (k - j)) (hP : 2 ^ (k - j) * P ≤ V + 2 * (2 ^ (k - j) * 2 ^ (k - j)) * J +
      2 ^ (k - j) * 2 ^ (k - j)) (hV : V < n) (hn : 2 ^ (4 * 2 ^ k) ≤ n) :
    2 ^ k * P + 2 * 2 ^ k ≤ 2 ^ (j + 1) * n := by
  set r := 2 ^ (k - j) with hr
  set m := 2 ^ k with hm
  set X := 2 ^ m with hX
  have hmr : m = r * 2 ^ j := by rw [hm, hr, ← pow_add]; congr 1; omega
  have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hrm : r ≤ m := by rw [hmr]; exact Nat.le_mul_of_pos_right r hj1
  have hJX : J ≤ X := by
    rw [hJ, hX]
    calc c ^ r ≤ (2 ^ j) ^ r := Nat.pow_le_pow_left (hc.trans Nat.lt_two_pow_self) r
      _ = 2 ^ (j * r) := by rw [← pow_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by
          rw [hmr, mul_comm r]
          exact Nat.mul_le_mul_right r Nat.lt_two_pow_self.le)
  have h2m : 2 * m ≤ X := two_mul_le k
  have hm2 : 2 ≤ m := by
    rw [hm]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX4 : X ^ 4 ≤ n := by rw [hX, ← pow_mul, mul_comm]; exact hn
  have hX2 : 4 ≤ X := by omega
  -- 2 r^2 J + r^2 + 2 r ≤ X^3 ≤ n
  have e1 : r * r * J ≤ m * m * X := Nat.mul_le_mul (Nat.mul_le_mul hrm hrm) hJX
  have e2 : 4 * (m * m) ≤ X * X := by nlinarith
  have e3 : 4 * (m * m * X) ≤ X * X * X := by nlinarith
  have e4 : X * X * X ≤ X ^ 4 := by
    rw [show X ^ 4 = X * X * X * X by ring]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have f1 : r * r ≤ m * m := Nat.mul_le_mul hrm hrm
  have f2 : X * X + 4 * X ≤ 2 * (X * X * X) := by nlinarith
  have f3 : 2 * (r * r * J) + r * r + 2 * r ≤ X * X * X := by linarith
  have hP' : r * P ≤ V + 2 * (r * r * J) + r * r := by
    have : 2 * (r * r) * J = 2 * (r * r * J) := by ring
    linarith
  have hrP : r * P + 2 * r ≤ 2 * n := by linarith
  calc m * P + 2 * m = 2 ^ j * (r * P + 2 * r) := by rw [hmr]; ring
    _ ≤ 2 ^ j * (2 * n) := Nat.mul_le_mul_left _ hrP
    _ = 2 ^ (j + 1) * n := by ring

end K939.Lem2

namespace K939
open Lem2

theorem lem2 {β : Type} (k n j : ℕ) (hk : 1 ≤ k) (hn : 2 ^ (4 * 2 ^ k) ≤ n) (hj : j ≤ k)
    (v : List β) (S : Finset β) (hS : S.card ≤ j) (hv : ∀ a ∈ v, a ∈ S)
    (hg : ∀ u, u.IsInfix v → Good u → u.length < n) :
    ∃ parts : List (List β), parts.flatten = v ∧
      (∀ x ∈ parts, x ≠ [] ∧ (x.length = 1 ∨ Sep v x)) ∧
      2 ^ k * parts.length + 2 * 2 ^ k ≤ 2 ^ j * n := by
  classical
  have hn1 : 2 * 2 ^ k ≤ n := (two_mul_le k).trans ((Nat.pow_le_pow_right (by norm_num)
    (Nat.le_mul_of_pos_left _ (by norm_num))).trans hn)
  induction j generalizing v S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    have hv0 : v = [] := by
      cases v with
      | nil => rfl
      | cons a v => exact absurd (hv a (by simp)) (by simp [hS0])
    subst hv0
    refine ⟨[], rfl, by simp, ?_⟩
    simpa using hn1
  | succ j ih =>
    by_cases hl : n ≤ v.length
    · have hng : ¬ Good v := fun hG => absurd (hg v (List.infix_refl v) hG) (by omega)
      have hne : v ≠ [] := by
        rintro rfl
        simp at hl
        have := @Nat.one_le_two_pow (4 * 2 ^ k)
        omega
      obtain ⟨a, ha, hsa⟩ : ∃ a ∈ v, ¬ Sep v [a] := by
        by_contra hc
        push Not at hc
        exact hng ⟨hne, hc⟩
      obtain ⟨L, c, R, rfl, hL, hR, hc⟩ := dec a _ ha hsa
      have haS : a ∈ S := hv a ha
      have hcard : (S.erase a).card ≤ j := by rw [Finset.card_erase_of_mem haS]; omega
      obtain ⟨PL, hPL1, hPL2, hPL3⟩ := ih (by omega) L (S.erase a) hcard
        (fun b hb => Finset.mem_erase.2 ⟨fun e => hL (e ▸ hb), hv b (by simp [hb])⟩)
        (fun u hu hG => hg u (hu.trans ⟨[], c ++ R, by simp⟩) hG)
      obtain ⟨PR, hPR1, hPR2, hPR3⟩ := ih (by omega) R (S.erase a) hcard
        (fun b hb => Finset.mem_erase.2 ⟨fun e => hR (e ▸ hb), hv b (by simp [hb])⟩)
        (fun u hu hG => hg u (hu.trans ⟨L ++ c, [], by simp⟩) hG)
      refine ⟨PL ++ c.map (fun b => [b]) ++ PR, ?_, ?_, ?_⟩
      · rw [List.flatten_append, List.flatten_append, hPL1, hPR1, flat_single]
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨h1, h2⟩ := hPL2 x hx
            refine ⟨h1, h2.imp_right fun h => sep_mono h ⟨[], c ++ R, by simp⟩⟩
          · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
            exact ⟨by simp, Or.inl rfl⟩
        · obtain ⟨h1, h2⟩ := hPR2 x hx
          refine ⟨h1, h2.imp_right fun h => sep_mono h ⟨L ++ c, [], by simp⟩⟩
      · have hcl : c.length ≤ 2 := by rcases hc with rfl | rfl <;> simp
        rw [List.length_append, List.length_append, List.length_map, pow_succ]
        have : 2 ^ k * c.length ≤ 2 * 2 ^ k := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hcl
        nlinarith
    · push Not at hl
      obtain ⟨parts, h1, h2, h3⟩ := small_case S (2 ^ (k - j)) (by positivity) v hv
      exact ⟨parts, h1, h2, bound k j n parts.length v.length _ S.card hj hS rfl h3 hl hn⟩

end K939
end

section
/-! Section 3 of the paper: the formula `K_n` occurs in every word over few letters. -/

namespace K939

namespace LOW

theorem sep_mono {β : Type} {u v x : List β} (h : u.IsInfix v) (H : Sep u x) : Sep v x := by
  obtain ⟨t, ht, hx⟩ := H
  exact ⟨t, ht, hx.trans h⟩

/-- a nonempty factor of a piece with two separated copies has two separated copies -/
theorem sep_infix {β : Type} {v x y : List β} (h : y.IsInfix x) (H : Sep v x) : Sep v y := by
  obtain ⟨s, e, rfl⟩ := h
  obtain ⟨t, ht, hx⟩ := H
  refine ⟨e ++ t ++ s, by simp [ht], List.IsInfix.trans ⟨s, e, ?_⟩ hx⟩
  simp only [List.append_assoc]

/-- a letter without two separated copies: one run of length at most two -/
theorem run {β : Type} {v : List β} {a : β} (ha : a ∈ v) (h : ¬ Sep v [a]) :
    ∃ p c q : List β, v = p ++ c ++ q ∧ a ∉ p ∧ a ∉ q ∧ c.length ≤ 2 := by
  classical
  obtain ⟨p, q, hp, rfl⟩ : ∃ p q : List β, a ∉ p ∧ v = p ++ a :: q := by
    clear h
    induction v with
    | nil => simp at ha
    | cons b v ih =>
      by_cases hb : a = b
      · subst hb; exact ⟨[], v, by simp, rfl⟩
      · obtain ⟨p, q, hp, rfl⟩ := ih ((List.mem_cons.1 ha).resolve_left hb)
        exact ⟨b :: p, q, by simp [hb, hp], rfl⟩
  have far : ∀ t q', q = t ++ a :: q' → t = [] := by
    rintro t q' rfl
    by_contra ht
    exact h ⟨t, ht, p, q', by simp⟩
  by_cases hq : a ∈ q
  · obtain ⟨t, q', rfl⟩ := List.append_of_mem hq
    obtain rfl := far t q' rfl
    refine ⟨p, [a, a], q', by simp, hp, fun hq' => ?_, by simp⟩
    obtain ⟨t, q'', rfl⟩ := List.append_of_mem hq'
    exact absurd (far (a :: t) q'' rfl) (by simp)
  · exact ⟨p, [a], q, by simp, hp, hq, by simp⟩
end LOW

/-- `N_1 = n`, `N_j = 2 N_{j-1} + 2`, i.e. `N_j + 2 = 2^(j-1) (n+2)` -/
theorem good_fac {β : Type} (n j : ℕ) (hn : 3 ≤ n) (hj : 1 ≤ j) (v : List β) (S : Finset β)
    (hS : S.card ≤ j) (hv : ∀ a ∈ v, a ∈ S) (hl : 2 ^ (j - 1) * (n + 2) ≤ v.length + 2) :
    ∃ u, u.IsInfix v ∧ Good u ∧ n ≤ u.length := by
  classical
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hl
  clear hj
  induction i generalizing v S with
  | zero =>
    have hl' : n ≤ v.length := by simpa using hl
    by_cases hg : Good v
    · exact ⟨v, List.infix_rfl, hg, hl'⟩
    have hv0 : v ≠ [] := by rintro rfl; simp at hl'; omega
    have : ∃ a ∈ v, ¬ Sep v [a] := by
      by_contra hc; push Not at hc; exact hg ⟨hv0, hc⟩
    obtain ⟨a, ha, hs⟩ := this
    obtain ⟨p, c, q, rfl, hp, hq, hc⟩ := LOW.run ha hs
    have one : ∀ b ∈ p ++ c ++ q, b = a := fun b hb =>
      Finset.card_le_one.1 (by omega) b (hv b hb) a (hv a ha)
    have hp0 : p = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb =>
      hp (one b (by simp [hb]) ▸ hb)
    have hq0 : q = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb =>
      hq (one b (by simp [hb]) ▸ hb)
    subst hp0 hq0
    simp at hl'; omega
  | succ i ih =>
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hl2 : 2 * (2 ^ i * (n + 2)) ≤ v.length + 2 := by rw [pow_succ] at hl; linarith
    have hnn : n + 2 ≤ 2 ^ i * (n + 2) := Nat.le_mul_of_pos_left _ h1
    by_cases hg : Good v
    · exact ⟨v, List.infix_rfl, hg, by omega⟩
    have hv0 : v ≠ [] := by rintro rfl; simp at hl2; omega
    have : ∃ a ∈ v, ¬ Sep v [a] := by
      by_contra hc; push Not at hc; exact hg ⟨hv0, hc⟩
    obtain ⟨a, ha, hs⟩ := this
    obtain ⟨p, c, q, rfl, hp, hq, hc⟩ := LOW.run ha hs
    have hcard : (S.erase a).card ≤ i + 1 := by
      rw [Finset.card_erase_of_mem (hv a ha)]; omega
    simp only [List.length_append] at hl2
    by_cases hpq : q.length ≤ p.length
    · obtain ⟨u, hu, hG, hU⟩ := ih p (S.erase a)
        (fun b hb => Finset.mem_erase.2 ⟨fun e => hp (e ▸ hb), hv b (by simp [hb])⟩) hcard (by omega)
      exact ⟨u, hu.trans ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix, hG, hU⟩
    · obtain ⟨u, hu, hG, hU⟩ := ih q (S.erase a)
        (fun b hb => Finset.mem_erase.2 ⟨fun e => hq (e ▸ hb), hv b (by simp [hb])⟩) hcard (by omega)
      exact ⟨u, hu.trans (List.suffix_append _ _).isInfix, hG, hU⟩

namespace LOW

/-- split pieces until there are exactly `n` -/
theorem split {β : Type} (Q : List β → Prop) (hQ : ∀ x y : List β, y.IsInfix x → Q x → Q y)
    (d : ℕ) (ps : List (List β)) (h0 : ∀ x ∈ ps, x ≠ [] ∧ Q x)
    (hd : ps.length + d ≤ ps.flatten.length) :
    ∃ ps' : List (List β), ps'.flatten = ps.flatten ∧ ps'.length = ps.length + d ∧
      ∀ x ∈ ps', x ≠ [] ∧ Q x := by
  induction d generalizing ps with
  | zero => exact ⟨ps, rfl, rfl, h0⟩
  | succ d ih =>
    have : ∃ x ∈ ps, 2 ≤ x.length := by
      by_contra hc
      push Not at hc
      have : ps.flatten.length ≤ ps.length := by
        rw [List.length_flatten]
        have := List.sum_le_card_nsmul (ps.map List.length) 1 (by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          have := hc x hx; omega)
        simpa using this
      omega
    obtain ⟨x, hx, h2⟩ := this
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    match x, h2 with
    | c :: e :: x', _ =>
      have hq := h0 (c :: e :: x') (by simp)
      have hf : (a ++ [c] :: (e :: x') :: b).flatten = (a ++ (c :: e :: x') :: b).flatten := by simp
      obtain ⟨ps', h1, h2, h3⟩ := ih (a ++ [c] :: (e :: x') :: b) (by
        intro y hy
        simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | rfl | hy
        · exact h0 y (by simp [hy])
        · exact ⟨by simp, hQ _ _ ⟨[], e :: x', by simp⟩ hq.2⟩
        · exact ⟨by simp, hQ _ _ ⟨[c], [], by simp⟩ hq.2⟩
        · exact h0 y (by simp [hy])) (by
        rw [hf]; simp only [List.length_append, List.length_cons] at hd ⊢; omega)
      refine ⟨ps', h1.trans hf, ?_, h3⟩
      rw [h2]; simp only [List.length_append, List.length_cons]; omega

theorem recur_len {β : Type} [Finite β] (Y : ℕ → β) (N : ℕ) :
    ∃ v : List β, v.length = N ∧ Recurs v Y :=
  ⟨_, REC.pre_length Y N, (REC.pre Y N).2⟩
end LOW

/-- (2): `n ≥ 2^(4·2^k)` forces `K_n` in every infinite word on at most `k` letters -/
theorem low {β : Type} [Fintype β] (Y : ℕ → β) (k n : ℕ) (hk1 : 1 ≤ k)
    (hk : Fintype.card β ≤ k) (hn : 2 ^ (4 * 2 ^ k) ≤ n) : Occurs (Kf n) Y := by
  classical
  have h3 : 3 ≤ n := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ 2 ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨v, hvl, hvr⟩ := LOW.recur_len Y (2 ^ (k - 1) * (n + 2))
  have ex : ∃ l, ∃ u : List β, u.length = l ∧ u.IsInfix v ∧ Good u ∧ n ≤ u.length := by
    obtain ⟨u, hu⟩ := good_fac n k h3 hk1 v Finset.univ hk (fun a _ => Finset.mem_univ a)
      (by omega)
    exact ⟨_, u, rfl, hu⟩
  obtain ⟨U, hUl, hUv, hUg, hUn⟩ := Nat.find_spec ex
  have hmin : ∀ u : List β, u.IsInfix v → Good u → u.length < U.length → u.length < n := by
    intro u hu hg hlt
    by_contra hc
    exact Nat.find_min ex (hUl ▸ hlt) ⟨u, rfl, hu, hg, by omega⟩
  have hUne : U ≠ [] := hUg.1
  have hdl : U.dropLast ++ [U.getLast hUne] = U := List.dropLast_append_getLast hUne
  have hDU : U.dropLast.IsInfix U := (List.dropLast_prefix U).isInfix
  obtain ⟨parts, hpf, hpp, hpc⟩ := lem2 k n k hk1 hn le_rfl U.dropLast Finset.univ hk
    (fun a _ => Finset.mem_univ a) (fun u hu hg => hmin u ((hu.trans hDU).trans hUv) hg (by
      have := hu.length_le
      rw [List.length_dropLast] at this
      have := List.length_pos_iff.2 hUne
      omega))
  have hpc' : parts.length + 2 ≤ n := by
    have : 2 ^ k * (parts.length + 2) ≤ 2 ^ k * n := by linarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have hfl : (parts ++ [[U.getLast hUne]]).flatten = U := by
    rw [List.flatten_append, hpf]; simpa using hdl
  have hall : ∀ x ∈ parts ++ [[U.getLast hUne]], x ≠ [] ∧ Sep U x := by
    intro x hx
    rcases List.mem_append.1 hx with hx' | hx'
    · refine ⟨(hpp x hx').1, ?_⟩
      rcases (hpp x hx').2 with h1 | h1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
        refine hUg.2 a ?_
        rw [← hfl]; exact List.mem_flatten.2 ⟨[a], hx, by simp⟩
      · exact LOW.sep_mono hDU h1
    · rw [List.mem_singleton.1 hx']
      exact ⟨by simp, hUg.2 _ (List.getLast_mem hUne)⟩
  have hlen : (parts ++ [[U.getLast hUne]]).length = parts.length + 1 := by simp
  obtain ⟨ps, h1, h2, h4⟩ := LOW.split (Sep U) (fun x y h H => LOW.sep_infix h H)
    (n - (parts.length + 1)) _ hall (by rw [hfl, hlen]; omega)
  exact lem1 n Y U (REC.infix_recurs hUv hvr) ps (h1.trans hfl) (by rw [h2, hlen]; omega) h4

end K939
end

section
/-! Section 5.3: a window of length `m` of the encoded word determines the source letter. -/

namespace K939
namespace ENC

theorem dm {s G r : ℕ} (hr : r < s + 1) :
    ((s + 1) * G + r) / (s + 1) = G ∧ ((s + 1) * G + r) % (s + 1) = r := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos s), Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem pm {m J c : ℕ} (hc : c < m) : (m * J + c) % m = c ∧ (m * J + c) / m = J := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

theorem bm_eq (s l : ℕ) : bm s l = (s + 1) * (l + 2) + (s + 1) + 1 := by unfold bm; ring

theorem bm_ge (s l : ℕ) : 3 * s + 4 ≤ bm s l := by
  rw [bm_eq]; nlinarith

theorem dig_inj {q : ℕ} (hq : 2 ≤ q) : ∀ n x y, x < q ^ n → y < q ^ n →
    (∀ t < n, dig q x t = dig q y t) → x = y := by
  intro n
  induction n with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ n ih =>
    intro x y hx hy h
    have h0 := h 0 (Nat.succ_pos n)
    simp only [dig, pow_zero, Nat.div_one] at h0
    have hq0 : 0 < q := by omega
    have e : x / q = y / q := by
      refine ih _ _ ?_ ?_ fun t ht => ?_
      · rw [Nat.div_lt_iff_lt_mul hq0]; rw [pow_succ] at hx; exact hx
      · rw [Nat.div_lt_iff_lt_mul hq0]; rw [pow_succ] at hy; exact hy
      · have := h (t + 1) (by omega)
        simp only [dig] at this ⊢
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, e, h0]

section L
variable (q s l : ℕ) (aC dC : ℕ → ℕ)

theorem eZ (J c : ℕ) (hc : c ≤ s) : encN q s l aC dC (bm s l * J + c) = 0 := by
  have h := pm (J := J) (show c < bm s l by have := bm_ge s l; omega)
  unfold encN; rw [h.1, if_pos hc]

theorem eS (J G : ℕ) (hG : G ≤ l + 2) : encN q s l aC dC (bm s l * J + (s + 1) * (G + 1)) = 1 := by
  have hb := bm_eq s l
  have e1 : (s + 1) * (G + 1) = (s + 1) * G + (s + 1) := by ring
  have hle : (s + 1) * G ≤ (s + 1) * (l + 2) := Nat.mul_le_mul_left _ hG
  have h := pm (J := J) (show (s + 1) * (G + 1) < bm s l by omega)
  unfold encN; rw [h.1, if_neg (by omega)]
  by_cases hG2 : G = l + 2
  · subst hG2; rw [if_pos (by omega)]
  · have hlt : (s + 1) * G < (s + 1) * (l + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [if_neg (by omega)]
    have e2 : (s + 1) * (G + 1) - (s + 1) = (s + 1) * G + 0 := by omega
    rw [if_pos (by rw [e2, (dm (Nat.succ_pos s)).2])]

theorem eA1 (J o : ℕ) (ho : o < s) :
    encN q s l aC dC (bm s l * J + (s + 2 + o)) = dig q (aC J) o := by
  have hb := bm_ge s l
  have h := pm (J := J) (show s + 2 + o < bm s l by omega)
  unfold encN; rw [h.1, h.2, if_neg (by omega), if_neg (by omega)]
  have e2 : s + 2 + o - (s + 1) = (s + 1) * 0 + (o + 1) := by omega
  have d := dm (s := s) (G := 0) (r := o + 1) (by omega)
  rw [e2, d.1, d.2, if_neg (by omega), if_pos rfl]
  rfl

theorem eD (J G o : ℕ) (hG1 : 1 ≤ G) (hG : G ≤ l) (ho : o < s) :
    encN q s l aC dC (bm s l * J + ((s + 1) * (G + 1) + 1 + o)) = dig q (dC J) ((G - 1) * s + o) := by
  have hb := bm_eq s l
  have e1 : (s + 1) * (G + 1) = (s + 1) * G + (s + 1) := by ring
  have hle : (s + 1) * G ≤ (s + 1) * l := Nat.mul_le_mul_left _ hG
  have e3 : (s + 1) * (l + 2) = (s + 1) * l + 2 * (s + 1) := by ring
  have h := pm (J := J) (show (s + 1) * (G + 1) + 1 + o < bm s l by omega)
  unfold encN; rw [h.1, h.2, if_neg (by omega), if_neg (by omega)]
  have e2 : (s + 1) * (G + 1) + 1 + o - (s + 1) = (s + 1) * G + (o + 1) := by omega
  have d := dm (s := s) (G := G) (r := o + 1) (by omega)
  rw [e2, d.1, d.2, if_neg (by omega), if_neg (by omega), if_pos hG]
  congr 1

theorem eA2 (J o : ℕ) (ho : o < s) :
    encN q s l aC dC (bm s l * J + ((s + 1) * (l + 2) + 1 + o)) = dig q (aC (J + 1)) o := by
  have hb := bm_eq s l
  have e1 : (s + 1) * (l + 2) = (s + 1) * (l + 1) + (s + 1) := by ring
  have h := pm (J := J) (show (s + 1) * (l + 2) + 1 + o < bm s l by omega)
  unfold encN; rw [h.1, h.2, if_neg (by omega), if_neg (by omega)]
  have e2 : (s + 1) * (l + 2) + 1 + o - (s + 1) = (s + 1) * (l + 1) + (o + 1) := by omega
  have d := dm (s := s) (G := l + 1) (r := o + 1) (by omega)
  rw [e2, d.1, d.2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1

/-- every cyclic run of `s + 1` residues not starting at `0` meets a separator -/
theorem sep_in (c₀ : ℕ) (h1 : 1 ≤ c₀) (h2 : c₀ < bm s l) :
    ∃ i ≤ s, ∃ G ≤ l + 2, (c₀ + i) % bm s l = (s + 1) * (G + 1) := by
  have hb := bm_eq s l
  have e3 : (s + 1) * (l + 3) = (s + 1) * (l + 2) + (s + 1) := by ring
  have e4 : (s + 1) * (l + 2 + 1) = (s + 1) * (l + 2) + (s + 1) := by ring
  by_cases ha : c₀ ≤ s + 1
  · refine ⟨s + 1 - c₀, by omega, 0, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hc : (s + 1) * (l + 2) + (s + 1) ≤ c₀ + s
  · refine ⟨(s + 1) * (l + 2) + s + 1 - c₀, by omega, l + 2, le_refl _, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd := Nat.div_add_mod (c₀ + s) (s + 1)
  have hr := Nat.mod_lt (c₀ + s) (show 0 < s + 1 by omega)
  set Q := (c₀ + s) / (s + 1)
  have hQ : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h, mul_zero] at hd; omega
    · exact h
  have eQ : (s + 1) * (Q - 1 + 1) = (s + 1) * Q := by rw [Nat.sub_add_cancel hQ]
  refine ⟨(s + 1) * Q - c₀, by omega, Q - 1, ?_, ?_⟩
  · by_contra hG
    have : (s + 1) * (l + 3) ≤ (s + 1) * Q := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [Nat.mod_eq_of_lt (by omega), eQ]; omega

theorem zr (a t : ℕ) (ht : t < bm s l) :
    (∀ i ≤ s, encN q s l aC dC (a + (t + i) % bm s l) = 0) ↔ (a + t) % bm s l = 0 := by
  have hm : 0 < bm s l := by have := bm_ge s l; omega
  have res : ∀ i, (a + (t + i) % bm s l) % bm s l = ((a + t) % bm s l + i) % bm s l := by
    intro i; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have pos : ∀ p, p = bm s l * (p / bm s l) + p % bm s l := fun p => (Nat.div_add_mod p _).symm
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi, G, hG, e⟩ := sep_in s l ((a + t) % bm s l) (by omega) (Nat.mod_lt _ hm)
    have h1 := h i hi
    rw [pos (a + (t + i) % bm s l), res, e, eS q s l aC dC _ G hG] at h1
    exact absurd h1 one_ne_zero
  · intro h i hi
    rw [pos (a + (t + i) % bm s l), res, h, zero_add, Nat.mod_eq_of_lt (a := i) (by have := bm_ge s l; omega)]
    exact eZ q s l aC dC _ i hi

theorem start (a m : ℕ) (hm : 0 < m) : a + (m - a % m) % m = m * ((a + m - 1) / m) := by
  have hd := Nat.div_add_mod a m
  have hr := Nat.mod_lt a hm
  by_cases h0 : a % m = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
    have e : a + m - 1 = m * (a / m) + (m - 1) := by omega
    rw [e, (pm (J := a / m) (show m - 1 < m by omega)).2]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    have e1 : m * (a / m + 1) = m * (a / m) + m := by ring
    have e : a + m - 1 = m * (a / m + 1) + (a % m - 1) := by omega
    rw [e, (pm (J := a / m + 1) (show a % m - 1 < m by omega)).2]; omega

/-- offset of the `o`-th digit of `A_j` in a window whose block start is at offset `t` -/
def xA (t o : ℕ) : ℕ := if t + 2 * s + 2 ≤ bm s l then t + (s + 2 + o) else t - (s + 1) + o

theorem readA (a j t o : ℕ) (h : a + t = bm s l * j) (ht : t < bm s l) (ho : o < s) :
    xA s l t o < bm s l ∧ encN q s l aC dC (a + xA s l t o) = dig q (aC j) o := by
  have hb := bm_eq s l
  have hg := bm_ge s l
  unfold xA
  by_cases hc : t + 2 * s + 2 ≤ bm s l
  · rw [if_pos hc]
    refine ⟨by omega, ?_⟩
    rw [show a + (t + (s + 2 + o)) = bm s l * j + (s + 2 + o) by omega]
    exact eA1 q s l aC dC j o ho
  · rw [if_neg hc]
    refine ⟨by omega, ?_⟩
    obtain ⟨j₁, rfl⟩ : ∃ j₁, j = j₁ + 1 := ⟨j - 1, by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, mul_zero] at h; omega
      · omega⟩
    have e1 : bm s l * (j₁ + 1) = bm s l * j₁ + bm s l := by ring
    rw [show a + (t - (s + 1) + o) = bm s l * j₁ + ((s + 1) * (l + 2) + 1 + o) by omega]
    exact eA2 q s l aC dC j₁ o ho

/-- offset of digit `(G-1) s + o` of `D_j` -/
def xD (t G o : ℕ) : ℕ :=
  if t + ((s + 1) * (G + 1) + 1 + o) < bm s l then t + ((s + 1) * (G + 1) + 1 + o)
  else t + ((s + 1) * (G + 1) + 1 + o) - bm s l

theorem readD (σ : ℕ) (hDD : ∀ j, aC (j + 1) = σ → dC j = dC (j + 1)) (a j t G o : ℕ)
    (h : a + t = bm s l * j) (ht : t < bm s l) (hG1 : 1 ≤ G) (hG : G ≤ l) (ho : o < s)
    (hσ : aC j = σ) :
    xD s l t G o < bm s l ∧ encN q s l aC dC (a + xD s l t G o) = dig q (dC j) ((G - 1) * s + o) := by
  have hb := bm_eq s l
  have hle : (s + 1) * (G + 1) ≤ (s + 1) * (l + 1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : (s + 1) * (l + 2) = (s + 1) * (l + 1) + (s + 1) := by ring
  unfold xD
  by_cases hc : t + ((s + 1) * (G + 1) + 1 + o) < bm s l
  · rw [if_pos hc]
    refine ⟨hc, ?_⟩
    rw [show a + (t + ((s + 1) * (G + 1) + 1 + o)) = bm s l * j + ((s + 1) * (G + 1) + 1 + o) by omega]
    exact eD q s l aC dC j G o hG1 hG ho
  · rw [if_neg hc]
    refine ⟨by omega, ?_⟩
    obtain ⟨j₁, rfl⟩ : ∃ j₁, j = j₁ + 1 := ⟨j - 1, by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, mul_zero] at h; omega
      · omega⟩
    have e1 : bm s l * (j₁ + 1) = bm s l * j₁ + bm s l := by ring
    rw [show a + (t + ((s + 1) * (G + 1) + 1 + o) - bm s l) = bm s l * j₁ + ((s + 1) * (G + 1) + 1 + o) by
      omega, eD q s l aC dC j₁ G o hG1 hG ho, hDD j₁ hσ]
end L

end ENC

open ENC in
theorem enc_win {β : Type} (q s l σ : ℕ) (aC dC : ℕ → ℕ) (src : ℕ → β) (hq : 2 ≤ q) (hs : 1 ≤ s)
    (hl : 1 ≤ l) (hA : ∀ j, aC j < q ^ s) (hD : ∀ j, dC j < q ^ (s * l))
    (hDD : ∀ j, aC (j + 1) = σ → dC j = dC (j + 1))
    (hsrc : ∀ j j', aC j = aC j' → (aC j = σ → dC j = dC j') → src j = src j') :
    Win (bm s l) (encN q s l aC dC) src := by
  intro a a' hw
  have hm : 0 < bm s l := by have := bm_ge s l; omega
  set t := (bm s l - a % bm s l) % bm s l with htd
  have ht : t < bm s l := Nat.mod_lt _ hm
  have h0 : (a + t) % bm s l = 0 := by
    rw [htd, start a _ hm]; exact Nat.mul_mod_right _ _
  have z := (zr q s l aC dC a t ht).2 h0
  have h0' : (a' + t) % bm s l = 0 := by
    refine (zr q s l aC dC a' t ht).1 fun i hi => ?_
    rw [← hw _ (Nat.mod_lt _ hm)]; exact z i hi
  have hmod : a % bm s l = a' % bm s l :=
    Nat.ModEq.add_right_cancel' t (h0.trans h0'.symm)
  refine ⟨hmod, ?_⟩
  have hj : a + t = bm s l * ((a + bm s l - 1) / bm s l) := by rw [htd]; exact start a _ hm
  have hj' : a' + t = bm s l * ((a' + bm s l - 1) / bm s l) := by rw [htd, hmod]; exact start a' _ hm
  set j := (a + bm s l - 1) / bm s l
  set j' := (a' + bm s l - 1) / bm s l
  have hAe : aC j = aC j' := by
    refine dig_inj hq s _ _ (hA j) (hA j') fun o ho => ?_
    obtain ⟨x1, x2⟩ := readA q s l aC dC a j t o hj ht ho
    obtain ⟨-, y2⟩ := readA q s l aC dC a' j' t o hj' ht ho
    rw [← x2, ← y2]; exact hw _ x1
  refine hsrc j j' hAe fun hσ => ?_
  have hσ' : aC j' = σ := hAe ▸ hσ
  refine dig_inj hq (s * l) _ _ (hD j) (hD j') fun u hu => ?_
  have hs0 : 0 < s := by omega
  have hul : u / s < l := by rw [Nat.div_lt_iff_lt_mul hs0]; rw [mul_comm]; exact hu
  have eu : (u / s + 1 - 1) * s + u % s = u := by rw [Nat.add_sub_cancel]; exact Nat.div_add_mod' u s
  have ho : u % s < s := Nat.mod_lt _ hs0
  obtain ⟨x1, x2⟩ := readD q s l aC dC σ hDD a j t (u / s + 1) (u % s) hj ht (Nat.le_add_left 1 _) hul ho hσ
  obtain ⟨-, y2⟩ := readD q s l aC dC σ hDD a' j' t (u / s + 1) (u % s) hj' ht (Nat.le_add_left 1 _) hul ho hσ'
  rw [eu] at x2 y2
  rw [← x2, ← y2]; exact hw _ x1

end K939
end

section
/-! Lemma 3 of the paper, for the word of section 4. -/

namespace K939
namespace LEM3

theorem pm {m J c : ℕ} (hc : c < m) : (m * J + c) % m = c ∧ (m * J + c) / m = J := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

theorem dig_inj {q : ℕ} (hq : 2 ≤ q) : ∀ n x y, x < q ^ n → y < q ^ n →
    (∀ t < n, dig q x t = dig q y t) → x = y := by
  intro n
  induction n with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ n ih =>
    intro x y hx hy h
    have h0 := h 0 (Nat.succ_pos n)
    simp only [dig, pow_zero, Nat.div_one] at h0
    have hq0 : 0 < q := by omega
    have e : x / q = y / q := by
      refine ih _ _ ?_ ?_ fun t ht => ?_
      · rw [Nat.div_lt_iff_lt_mul hq0]; rw [pow_succ] at hx; exact hx
      · rw [Nat.div_lt_iff_lt_mul hq0]; rw [pow_succ] at hy; exact hy
      · have := h (t + 1) (by omega)
        simp only [dig] at this ⊢
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, e, h0]

theorem nu_odd {i : ℕ} (hi : i % 2 = 1) : padicValNat 2 i = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem nu_mul (t u : ℕ) (hu : u % 2 = 1) : padicValNat 2 (2 ^ t * u) = t := by
  rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) (by omega), padicValNat.prime_pow, nu_odd hu,
    add_zero]

theorem bw_le (r M j : ℕ) : bw r M j ≤ 2 := by
  unfold bw; split_ifs <;> omega

theorem bw_lt (r M j : ℕ) (h : j % r ≠ 0) : bw r M j < 2 := by
  unfold bw; rw [if_neg h]; omega

/-- the parity of the valuation, read from a letter code -/
def cpar (g h c : ℕ) : ℕ :=
  if c < 63 then 0 else if c < 66 then c - 64 else if c < 66 + (h - g) then (c - 66 + g) % 2
  else c - 66 - (h - g)

theorem cpar_w (g h r M i : ℕ) : cpar g h (wsec g h r M i) = padicValNat 2 i % 2 := by
  have hb := bw_le r M ((i - 1) / 2)
  unfold wsec
  by_cases h1 : i % 2 = 1
  · rw [if_pos h1, nu_odd h1]; unfold cpar; rw [if_pos (by omega)]
  · rw [if_neg h1]
    unfold cpar
    split_ifs <;> omega

theorem w_odd (g h r M x : ℕ) (hx : x % 2 = 1) : wsec g h r M x = 3 * (x % 21) + bw r M ((x - 1) / 2) := by
  unfold wsec; rw [if_pos hx]

theorem w_even (g h r M x : ℕ) (hx : x % 2 = 0) : 64 ≤ wsec g h r M x := by
  unfold wsec; rw [if_neg (by omega)]; split_ifs <;> omega

theorem first_mul (a m : ℕ) (hm : 0 < m) : ∃ d < m, (a + d) % m = 0 := by
  have hd := Nat.div_add_mod a m
  have hr := Nat.mod_lt a hm
  by_cases h0 : a % m = 0
  · exact ⟨0, hm, by rw [add_zero, h0]⟩
  · refine ⟨m - a % m, by omega, ?_⟩
    have e1 : m * (a / m + 1) = m * (a / m) + m := by ring
    rw [show a + (m - a % m) = m * (a / m + 1) by omega]; exact Nat.mul_mod_right _ _

end LEM3

open LEM3 in
/-- Lemma 3 (positions from 1) -/
theorem lem3 (n g h r M : ℕ) (hn : 3 ≤ n) (hg : 2 ^ g ≤ n) (hg' : n < 2 ^ (g + 1)) (hr : r = g + 5)
    (hM : M = 8 * n + 1) (hh : 4 * r * n < 2 ^ h) (a p L : ℕ) (ha : 1 ≤ a) (hp : 0 < p)
    (heq : ∀ j < L, wsec g h r M (a + j) = wsec g h r M (a + p + j)) :
    L < 4 * 2 ^ padicValNat 2 p ∧ (2 ≤ L → 2 ∣ p ∧ 21 ∣ p ∧ 5 * L < p) ∧
      (4 * r ≤ L → 2 * n * L < p) := by
  set s := padicValNat 2 p with hs
  have hdv : 2 ^ s ∣ p := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (s + 1) ∣ p := pow_succ_padicValNat_not_dvd hp.ne'
  obtain ⟨u, hu⟩ := hdv
  have hu2 : u % 2 = 1 := by
    by_contra hc
    apply hnd
    obtain ⟨v, hv⟩ : 2 ∣ u := by omega
    exact ⟨v, by rw [hu, hv, pow_succ]; ring⟩
  have hs0 : 0 < 2 ^ s := by positivity
  -- an equal pair of letters at positions `x`, `x + p` inside the window
  have pair : ∀ x, a ≤ x → x < a + L → wsec g h r M x = wsec g h r M (x + p) := by
    intro x h1 h2
    have := heq (x - a) (by omega)
    rwa [show a + (x - a) = x by omega, show a + p + (x - a) = x + p by omega] at this
  -- (i)
  have h1 : L < 4 * 2 ^ s := by
    by_contra hL
    have hd := Nat.div_add_mod a (4 * 2 ^ s)
    have hr' := Nat.mod_lt a (show 0 < 4 * 2 ^ s by omega)
    obtain ⟨k, hk1, hk2⟩ : ∃ k, a ≤ 2 ^ (s + 1) * (2 * k + 1) ∧ 2 ^ (s + 1) * (2 * k + 1) < a + 4 * 2 ^ s := by
      have e0 : ∀ k, 2 ^ (s + 1) * (2 * k + 1) = 4 * 2 ^ s * k + 2 * 2 ^ s := fun k => by ring
      by_cases hc : a % (4 * 2 ^ s) ≤ 2 * 2 ^ s
      · exact ⟨a / (4 * 2 ^ s), by rw [e0]; omega, by rw [e0]; omega⟩
      · have e1 : 4 * 2 ^ s * (a / (4 * 2 ^ s) + 1) = 4 * 2 ^ s * (a / (4 * 2 ^ s)) + 4 * 2 ^ s := by ring
        exact ⟨a / (4 * 2 ^ s) + 1, by rw [e0, e1]; omega, by rw [e0, e1]; omega⟩
    have e := congrArg (cpar g h) (pair _ hk1 (by omega))
    rw [cpar_w, cpar_w, show 2 ^ (s + 1) * (2 * k + 1) + p = 2 ^ s * (2 * (2 * k + 1) + u) by
      rw [hu, pow_succ]; ring, nu_mul _ _ (by omega), nu_mul _ _ (by omega)] at e
    omega
  -- (ii)
  have h2 : 2 ≤ L → 2 ∣ p ∧ 21 ∣ p ∧ 5 * L < p := by
    intro hL
    obtain ⟨x, hx1, hx2, hxo⟩ : ∃ x, a ≤ x ∧ x < a + L ∧ x % 2 = 1 := by
      by_cases ho : a % 2 = 1
      · exact ⟨a, le_refl _, by omega, ho⟩
      · exact ⟨a + 1, by omega, by omega, by omega⟩
    have e := pair x hx1 hx2
    have hxp : (x + p) % 2 = 1 := by
      by_contra hc
      have := w_even g h r M (x + p) (by omega)
      have := bw_le r M ((x - 1) / 2)
      rw [w_odd g h r M x hxo] at e; omega
    rw [w_odd g h r M x hxo, w_odd g h r M _ hxp] at e
    have b1 := bw_le r M ((x - 1) / 2)
    have b2 := bw_le r M ((x + p - 1) / 2)
    have h21 : 21 ∣ p := by omega
    refine ⟨by omega, h21, ?_⟩
    have hc : Nat.Coprime 21 (2 ^ s) := Nat.Coprime.pow_right s (by norm_num)
    have := Nat.le_of_dvd hp (hc.mul_dvd_of_dvd_of_dvd h21 ⟨u, hu⟩)
    omega
  refine ⟨h1, h2, fun hL => ?_⟩
  -- (iii)
  have hr5 : 5 ≤ r := by omega
  obtain ⟨-, h21, -⟩ := h2 (by omega)
  obtain ⟨P2, hP2⟩ : 2 ∣ p := (h2 (by omega)).1
  set j₀ := a / 2
  have hb : ∀ t < 2 * r, bw r M (j₀ + t) = bw r M (j₀ + P2 + t) := by
    intro t ht
    have hx1 : a ≤ 2 * (j₀ + t) + 1 := by omega
    have hx2 : 2 * (j₀ + t) + 1 < a + L := by omega
    have e := pair _ hx1 hx2
    rw [w_odd g h r M _ (by omega), w_odd g h r M _ (by omega)] at e
    rw [show (2 * (j₀ + t) + 1 - 1) / 2 = j₀ + t by omega,
      show (2 * (j₀ + t) + 1 + p - 1) / 2 = j₀ + P2 + t by omega] at e
    omega
  obtain ⟨d, hd, hd0⟩ := first_mul j₀ r (by omega)
  obtain ⟨c, hc⟩ : r ∣ j₀ + d := Nat.dvd_of_mod_eq_zero hd0
  -- the marker `2` at `j₀ + d` forces `r ∣ P2`
  have hmark := hb d (by omega)
  have hb2 : bw r M (j₀ + d) = 2 := by unfold bw; rw [if_pos hd0]
  have hrP : (j₀ + P2 + d) % r = 0 := by
    by_contra hc'
    have := bw_lt r M _ hc'
    omega
  obtain ⟨e, he⟩ : r ∣ P2 := by
    have : r ∣ j₀ + P2 + d := Nat.dvd_of_mod_eq_zero hrP
    have h3 : j₀ + P2 + d = (j₀ + d) + P2 := by ring
    rw [h3] at this
    exact (Nat.dvd_add_right ⟨c, hc⟩).1 this
  -- the binary digits give `c ≡ c + e (mod M)`
  have hM2 : M < 2 ^ (r - 1) := by
    rw [show r - 1 = (g + 1) + 3 by omega, pow_add]; omega
  have hcm : c % M = (c + e) % M := by
    have hM0 : 0 < M := by omega
    refine dig_inj (le_refl 2) (r - 1) _ _ (lt_of_lt_of_le (Nat.mod_lt c hM0) hM2.le)
      (lt_of_lt_of_le (Nat.mod_lt (c + e) hM0) hM2.le) fun t' ht' => ?_
    have ht := hb (d + (r - 1 - t')) (by omega)
    rw [show j₀ + (d + (r - 1 - t')) = r * c + (r - 1 - t') by omega,
      show j₀ + P2 + (d + (r - 1 - t')) = r * (c + e) + (r - 1 - t') by rw [he, mul_add]; omega] at ht
    have p1 := pm (J := c) (show r - 1 - t' < r by omega)
    have p2 := pm (J := c + e) (show r - 1 - t' < r by omega)
    unfold bw at ht
    rw [p1.1, p2.1, if_neg (by omega), if_neg (by omega), p1.2, p2.2,
      show r - 1 - (r - 1 - t') = t' by omega] at ht
    exact ht
  have hMe : M ∣ e := by
    have h' : c + 0 ≡ c + e [MOD M] := by rw [add_zero]; exact hcm
    exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' c h').symm
  have hMp : M ∣ p := by
    obtain ⟨f, hf⟩ := hMe
    exact ⟨2 * r * f, by rw [hP2, he, hf]; ring⟩
  have hcop : Nat.Coprime M (2 ^ s) := Nat.Coprime.pow_right s (by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega)
  have hle := Nat.le_of_dvd hp (hcop.mul_dvd_of_dvd_of_dvd hMp ⟨u, hu⟩)
  have h4 : M * (L + 1) ≤ 4 * p := by
    calc M * (L + 1) ≤ M * (4 * 2 ^ s) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (M * 2 ^ s) := by ring
      _ ≤ 4 * p := by omega
  rw [hM] at h4
  nlinarith

end K939
end

section
/-! Section 4.2: the word of section 4 avoids `K_n`. -/

namespace K939.AVOID

open K939

/-! ### Factors -/

theorem facAt_append {α : Type} {u v : List α} {w : ℕ → α} {i : ℕ} (h : FacAt (u ++ v) w i) :
    FacAt u w i ∧ FacAt v w (i + u.length) := by
  constructor
  · intro j
    have hj := j.2
    have := h ⟨j.1, by rw [List.length_append]; omega⟩
    simp only [List.get_eq_getElem] at this ⊢
    rw [List.getElem_append_left hj] at this
    exact this
  · intro j
    have hj := j.2
    have := h ⟨u.length + j.1, by rw [List.length_append]; omega⟩
    simp only [List.get_eq_getElem] at this ⊢
    rw [List.getElem_append_right (by omega)] at this
    rw [Nat.add_assoc]
    simpa using this

theorem facAt_eq {α : Type} {v : List α} {w : ℕ → α} {i i' : ℕ} (h1 : FacAt v w i) (h2 : FacAt v w i')
    (j : ℕ) (hj : j < v.length) : w (i + j) = w (i' + j) := by
  have e1 := h1 ⟨j, hj⟩
  have e2 := h2 ⟨j, hj⟩
  simp only at e1 e2
  rw [e1, e2]

theorem frag_E (f : ℕ → List ℕ) (E : List ℕ) (w : ℕ → ℕ) (c : ℕ)
    (h : FacAt ((E ++ 0 :: E ++ 1 :: E).flatMap f) w c) :
    FacAt (E.flatMap f) w c ∧ FacAt (f 0) w (c + (E.flatMap f).length) ∧
      FacAt (E.flatMap f) w (c + (E.flatMap f).length + (f 0).length) ∧
      FacAt (f 1) w (c + (E.flatMap f).length + (f 0).length + (E.flatMap f).length) ∧
      FacAt (E.flatMap f) w
        (c + (E.flatMap f).length + (f 0).length + (E.flatMap f).length + (f 1).length) := by
  have eq : (E ++ 0 :: E ++ 1 :: E).flatMap f =
      E.flatMap f ++ (f 0 ++ (E.flatMap f ++ (f 1 ++ E.flatMap f))) := by
    simp [List.flatMap_append, List.flatMap_cons]
  rw [eq] at h
  obtain ⟨h1, h2⟩ := facAt_append h
  obtain ⟨h3, h4⟩ := facAt_append h2
  obtain ⟨h5, h6⟩ := facAt_append h4
  obtain ⟨h7, h8⟩ := facAt_append h6
  exact ⟨h1, h3, h5, h7, h8⟩

theorem frag_X (f : ℕ → List ℕ) (x y : ℕ) (w : ℕ → ℕ) (d : ℕ) (h : FacAt ([x, y, x].flatMap f) w d) :
    FacAt (f x) w d ∧ FacAt (f x) w (d + (f x).length + (f y).length) := by
  have eq : [x, y, x].flatMap f = f x ++ (f y ++ f x) := by simp [List.flatMap_cons]
  rw [eq] at h
  obtain ⟨h1, h2⟩ := facAt_append h
  obtain ⟨_, h4⟩ := facAt_append h2
  exact ⟨h1, h4⟩

/-! ### The block `B` -/

theorem len_B (f : ℕ → List ℕ) (n : ℕ) :
    (((List.range n).map fun i => 4 * i + 2).flatMap f).length =
      ∑ i ∈ Finset.range n, (f (4 * i + 2)).length := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

theorem piece (f : ℕ → List ℕ) (w : ℕ → ℕ) (c : ℕ) (n : ℕ) :
    FacAt (((List.range n).map fun i => 4 * i + 2).flatMap f) w c →
      ∀ i < n, FacAt (f (4 * i + 2)) w (c + ∑ j ∈ Finset.range i, (f (4 * j + 2)).length) := by
  induction n with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h
    rw [List.range_succ, List.map_append, List.flatMap_append] at h
    obtain ⟨h1, h2⟩ := facAt_append h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h1 i hlt
    · rw [len_B] at h2
      simpa using h2

theorem locate (a : ℕ → ℕ) (n e : ℕ) (he : e < ∑ i ∈ Finset.range n, a i) :
    ∃ i < n, ∃ e' < a i, e = (∑ j ∈ Finset.range i, a j) + e' := by
  induction n with
  | zero => simp at he
  | succ k ih =>
    rw [Finset.sum_range_succ] at he
    by_cases hk : e < ∑ i ∈ Finset.range k, a i
    · obtain ⟨i, hi, e', he', rfl⟩ := ih hk
      exact ⟨i, by omega, e', he', rfl⟩
    · exact ⟨k, by omega, e - ∑ i ∈ Finset.range k, a i, by omega, by omega⟩

/-! ### The letters of `wsec` -/

theorem wsec_odd_lt (g h r M i : ℕ) (hi : i % 2 = 1) : wsec g h r M i < 63 := by
  unfold wsec
  rw [if_pos hi]
  have h1 : i % 21 < 21 := Nat.mod_lt _ (by norm_num)
  have h2 : bw r M ((i - 1) / 2) ≤ 2 := by
    unfold bw
    split_ifs
    · exact le_rfl
    · exact le_trans (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) (by norm_num)
  omega

theorem wsec_even (g h r M i : ℕ) (hi : i % 2 = 0) : wsec g h r M i =
    if padicValNat 2 i < g then 64 + padicValNat 2 i % 2
    else if padicValNat 2 i < h then 66 + (padicValNat 2 i - g)
    else 66 + (h - g) + padicValNat 2 i % 2 := by
  unfold wsec
  rw [if_neg (by omega)]

theorem valA (g h r M X a : ℕ) (hga : g ≤ a) (hah : a < h) (hX : wsec g h r M X = 66 + (a - g)) :
    padicValNat 2 X = a := by
  rcases Nat.mod_two_eq_zero_or_one X with he | ho
  · rw [wsec_even g h r M X he] at hX
    split_ifs at hX <;> omega
  · have := wsec_odd_lt g h r M X ho
    omega

theorem valB (g h r M X b : ℕ) (hX : wsec g h r M X = 66 + (h - g) + b) : h ≤ padicValNat 2 X := by
  rcases Nat.mod_two_eq_zero_or_one X with he | ho
  · rw [wsec_even g h r M X he] at hX
    split_ifs at hX <;> omega
  · have := wsec_odd_lt g h r M X ho
    omega

theorem mod_of_val {Q a : ℕ} (hQ : Q ≠ 0) (ha : padicValNat 2 Q = a) : Q % 2 ^ (a + 1) = 2 ^ a := by
  have h1 : 2 ^ a ∣ Q := by rw [← ha]; exact pow_padicValNat_dvd
  have h2 : ¬ 2 ^ (a + 1) ∣ Q := by rw [← ha]; exact pow_succ_padicValNat_not_dvd hQ
  obtain ⟨c, rfl⟩ := h1
  have hc : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · exfalso
      apply h2
      obtain ⟨d, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      exact ⟨d, by ring⟩
    · exact h
  rw [pow_succ, Nat.mul_mod_mul_left, hc, mul_one]

/-- the key step of case `S < 4rn` -/
theorem key (g h r M t P Q p : ℕ) (hgt : g ≤ t) (ht : 1 ≤ t) (hth : t < h) (hP : P ≠ 0)
    (hdvd : 2 ^ t ∣ P) (hQ : Q ≠ 0) (h1 : wsec g h r M Q = wsec g h r M P)
    (h2 : wsec g h r M (Q + p) = wsec g h r M P) : 2 ^ (t + 1) ∣ p := by
  have hta : t ≤ padicValNat 2 P := (padicValNat_dvd_iff_le hP).mp hdvd
  have hPe : P % 2 = 0 := by
    have : 2 ∣ P := dvd_trans (dvd_pow_self 2 (by omega : t ≠ 0)) hdvd
    omega
  have hQp : Q + p ≠ 0 := by omega
  by_cases hah : padicValNat 2 P < h
  · have hw : wsec g h r M P = 66 + (padicValNat 2 P - g) := by
      rw [wsec_even g h r M P hPe, if_neg (by omega), if_pos hah]
    rw [hw] at h1 h2
    have e1 := valA g h r M Q _ (by omega) hah h1
    have e2 := valA g h r M (Q + p) _ (by omega) hah h2
    have m1 := mod_of_val hQ e1
    have m2 := mod_of_val hQp e2
    have hd : 2 ^ (padicValNat 2 P + 1) ∣ p := by
      have hm : Q ≡ Q + p [MOD 2 ^ (padicValNat 2 P + 1)] := by
        unfold Nat.ModEq
        rw [m1, m2]
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right Q p)).mp hm
      simpa using this
    exact dvd_trans (pow_dvd_pow 2 (by omega)) hd
  · have hw : wsec g h r M P = 66 + (h - g) + padicValNat 2 P % 2 := by
      rw [wsec_even g h r M P hPe, if_neg (by omega), if_neg hah]
    rw [hw] at h1 h2
    have e1 := valB g h r M Q _ h1
    have e2 := valB g h r M (Q + p) _ h2
    have d1 : 2 ^ h ∣ Q := (padicValNat_dvd_iff_le hQ).mpr e1
    have d2 : 2 ^ h ∣ Q + p := (padicValNat_dvd_iff_le hQp).mpr e2
    have hd : 2 ^ h ∣ p := (Nat.dvd_add_right d1).mp d2
    exact dvd_trans (pow_dvd_pow 2 (by omega)) hd

/-! ### Lemma 3 on factors of the shifted word -/

theorem rep (n g h r M : ℕ) (hn : 3 ≤ n) (hg : 2 ^ g ≤ n) (hg' : n < 2 ^ (g + 1)) (hr : r = g + 5)
    (hM : M = 8 * n + 1) (hh : 4 * r * n < 2 ^ h) (v : List ℕ) (i i' p : ℕ) (hp : 0 < p)
    (hi' : i' = i + p) (h1 : FacAt v (fun j => wsec g h r M (j + 1)) i)
    (h2 : FacAt v (fun j => wsec g h r M (j + 1)) i') :
    v.length < 4 * 2 ^ padicValNat 2 p ∧ (2 ≤ v.length → 2 ∣ p ∧ 21 ∣ p ∧ 5 * v.length < p) ∧
      (4 * r ≤ v.length → 2 * n * v.length < p) := by
  apply lem3 n g h r M hn hg hg' hr hM hh (i + 1) p v.length (by omega) hp
  intro j hj
  have e := facAt_eq h1 h2 j hj
  rw [show i + 1 + j = i + j + 1 by omega, show i + 1 + p + j = i' + j + 1 by omega]
  exact e

theorem starts (n g h r M : ℕ) (hn : 3 ≤ n) (hg : 2 ^ g ≤ n) (hg' : n < 2 ^ (g + 1)) (hr : r = g + 5)
    (hM : M = 8 * n + 1) (hh : 4 * r * n < 2 ^ h) (v : List ℕ) (t i i' : ℕ)
    (hv : 4 * 2 ^ t < v.length) (h1 : FacAt v (fun j => wsec g h r M (j + 1)) i)
    (h2 : FacAt v (fun j => wsec g h r M (j + 1)) i') : i ≡ i' [MOD 2 ^ (t + 1)] := by
  have one : ∀ a b, a < b → FacAt v (fun j => wsec g h r M (j + 1)) a →
      FacAt v (fun j => wsec g h r M (j + 1)) b → a ≡ b [MOD 2 ^ (t + 1)] := by
    intro a b hab ha hb
    have hp : 0 < b - a := by omega
    have hl := (rep n g h r M hn hg hg' hr hM hh v a b (b - a) hp (by omega) ha hb).1
    have hlt : t + 1 ≤ padicValNat 2 (b - a) := by
      by_contra hc
      have : 2 ^ padicValNat 2 (b - a) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hd : 2 ^ (t + 1) ∣ b - a := (padicValNat_dvd_iff_le (by omega)).mpr hlt
    exact (Nat.modEq_iff_dvd' (by omega)).mpr hd
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact one i i' hlt h1 h2
  · rw [heq]
  · exact (one i' i hgt h2 h1).symm

/-! ### The theorem -/

theorem avoid (n g h r M : ℕ) (hn : 3 ≤ n) (hg : 2 ^ g ≤ n) (hg' : n < 2 ^ (g + 1)) (hr : r = g + 5)
    (hM : M = 8 * n + 1) (hh : 4 * r * n < 2 ^ h) :
    ¬ Occurs (Kf n) (fun j => wsec g h r M (j + 1)) := by
  rintro ⟨f, hne, hocc⟩
  have hg1 : 1 ≤ g := by
    by_contra h0
    have h00 : g = 0 := by omega
    subst h00
    simp at hg'
    omega
  -- fragments
  have memX : ∀ i < n, [4 * i + 2, 4 * i + 4, 4 * i + 2] ∈ Kf n := fun i hi => by
    unfold Kf
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have memE : ∀ E ∈ Elist n, E ++ 0 :: E ++ 1 :: E ∈ Kf n := fun E hE => by
    unfold Kf
    exact List.mem_append_right _ (List.mem_map.mpr ⟨E, hE, rfl⟩)
  have memB : ((List.range n).map fun i => 4 * i + 2) ∈ Elist n := by simp [Elist]
  have memL : ∀ i < n, [4 * i + 3, 4 * i + 4, 4 * i + 5] ∈ Elist n := fun i hi => by
    unfold Elist
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have neX : ∀ i < n, f (4 * i + 2) ≠ [] := fun i hi => hne _ (memX i hi) _ (by simp)
  have neL : ∀ i < n, f (4 * i + 3) ≠ [] := fun i hi =>
    hne _ (memE _ (memL i hi)) _ (by simp)
  have neR : ∀ i < n, f (4 * i + 5) ≠ [] := fun i hi =>
    hne _ (memE _ (memL i hi)) _ (by simp)
  -- the longest word of E
  obtain ⟨Es, hEs, hmax⟩ := Finset.exists_max_image (Elist n).toFinset
    (fun E => (E.flatMap f).length) ⟨_, List.mem_toFinset.mpr memB⟩
  rw [List.mem_toFinset] at hEs
  set S := (Es.flatMap f).length with hSdef
  have hBn : n ≤ (((List.range n).map fun i => 4 * i + 2).flatMap f).length := by
    rw [len_B]
    have : ∑ _i ∈ Finset.range n, 1 ≤ ∑ i ∈ Finset.range n, (f (4 * i + 2)).length :=
      Finset.sum_le_sum fun i hi =>
        List.length_pos_of_ne_nil (neX i (Finset.mem_range.mp hi))
    simpa using this
  have hBS : (((List.range n).map fun i => 4 * i + 2).flatMap f).length ≤ S :=
    hmax _ (List.mem_toFinset.mpr memB)
  have hS3 : 3 ≤ S := by omega
  -- t = log2 S
  set t := Nat.log 2 S with htdef
  have ht1 : 2 ^ t ≤ S := Nat.pow_log_le_self 2 (by omega)
  have ht2 : S < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) S
  -- the occurrence of the longest E
  obtain ⟨c, hc⟩ := hocc _ (memE _ hEs)
  obtain ⟨c1, c2, c3, c4, c5⟩ := frag_E f Es _ c hc
  have hG : 4 * S < (f 0).length := by
    have := (rep n g h r M hn hg hg' hr hM hh _ c _ (S + (f 0).length) (by omega) (by omega)
      c1 c3).2.1 (by omega)
    omega
  have hH : 4 * S < (f 1).length := by
    have := (rep n g h r M hn hg hg' hr hM hh _ _ _ (S + (f 1).length) (by omega) (by omega)
      c3 c5).2.1 (by omega)
    omega
  -- all words of E have length S
  have allS : ∀ E ∈ Elist n, (E.flatMap f).length = S := by
    intro E hE
    obtain ⟨cE, hcE⟩ := hocc _ (memE _ hE)
    obtain ⟨_, d2, _, d4, _⟩ := frag_E f E _ cE hcE
    have m1 := starts n g h r M hn hg hg' hr hM hh _ t _ _ (by omega) d2 c2
    have m2 := starts n g h r M hn hg hg' hr hM hh _ t _ _ (by omega) d4 c4
    have hle : (E.flatMap f).length ≤ S := hmax _ (List.mem_toFinset.mpr hE)
    have m3 : (E.flatMap f).length ≡ S [MOD 2 ^ (t + 1)] := by
      have m2' : (cE + (E.flatMap f).length) + ((f 0).length + (E.flatMap f).length) ≡
          (c + S) + ((f 0).length + S) [MOD 2 ^ (t + 1)] := by
        rw [show (cE + (E.flatMap f).length) + ((f 0).length + (E.flatMap f).length) =
          cE + (E.flatMap f).length + (f 0).length + (E.flatMap f).length by omega,
          show (c + S) + ((f 0).length + S) = c + S + (f 0).length + S by omega]
        exact m2
      have := Nat.ModEq.add_left_cancel m1 m2'
      exact Nat.ModEq.add_left_cancel' _ this
    unfold Nat.ModEq at m3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ht2] at m3
    exact m3
  have hB : (((List.range n).map fun i => 4 * i + 2).flatMap f).length = S := allS _ memB
  have hT : ∀ i < n, (f (4 * i + 4)).length + 2 ≤ S := by
    intro i hi
    have e := allS _ (memL i hi)
    have l1 := List.length_pos_of_ne_nil (neL i hi)
    have l2 := List.length_pos_of_ne_nil (neR i hi)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at e
    omega
  have hXS : ∀ i < n, (f (4 * i + 2)).length ≤ S := by
    intro i hi
    rw [← hB, len_B]
    exact Finset.single_le_sum (f := fun j => (f (4 * j + 2)).length) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  by_cases hcase : 4 * r * n ≤ S
  · -- Case S ≥ 4rn
    obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.range n)
      (fun i => (f (4 * i + 2)).length) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hi' := Finset.mem_range.mp hi
    have hsum : S ≤ n * (f (4 * i + 2)).length := by
      rw [← hB, len_B]
      have := Finset.sum_le_card_nsmul (Finset.range n) (fun j => (f (4 * j + 2)).length)
        (f (4 * i + 2)).length himax
      simpa using this
    have h4r : 4 * r ≤ (f (4 * i + 2)).length := by
      have : n * (4 * r) ≤ n * (f (4 * i + 2)).length := by
        calc n * (4 * r) = 4 * r * n := by ring
          _ ≤ S := hcase
          _ ≤ _ := hsum
      exact Nat.le_of_mul_le_mul_left this (by omega)
    obtain ⟨d, hd⟩ := hocc _ (memX i hi')
    obtain ⟨x1, x2⟩ := frag_X f _ _ _ d hd
    have := (rep n g h r M hn hg hg' hr hM hh _ d _
      ((f (4 * i + 2)).length + (f (4 * i + 4)).length) (by
        have := List.length_pos_of_ne_nil (neX i hi'); omega) (by omega) x1 x2).2.2 h4r
    have hTi := hT i hi'
    have e2 : 2 * n * (f (4 * i + 2)).length = 2 * (n * (f (4 * i + 2)).length) := by ring
    have hXi := hXS i hi'
    omega
  · -- Case S < 4rn
    have hth : t < h := by
      by_contra hc'
      have : 2 ^ h ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hgt : g ≤ t := by
      by_contra hc'
      have : 2 ^ (t + 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨cB, hcB⟩ := hocc _ (memE _ memB)
    have hBocc := (frag_E f _ _ cB hcB).1
    -- a multiple of 2^t inside the copy of B (paper positions cB+1 .. cB+S)
    set P := 2 ^ t * (cB / 2 ^ t + 1) with hPdef
    have hP1 : cB + 1 ≤ P := by
      have := Nat.div_add_mod cB (2 ^ t)
      have := Nat.mod_lt cB (show 0 < 2 ^ t by positivity)
      rw [hPdef, Nat.mul_add, Nat.mul_one]
      omega
    have hP2 : P ≤ cB + 2 ^ t := by
      have := Nat.div_add_mod cB (2 ^ t)
      rw [hPdef, Nat.mul_add, Nat.mul_one]
      omega
    have he0 : P - (cB + 1) < ∑ i ∈ Finset.range n, (f (4 * i + 2)).length := by
      rw [← len_B, hB]
      omega
    obtain ⟨i, hi, e', he', hee⟩ := locate (fun i => (f (4 * i + 2)).length) n _ he0
    have hpc := piece f _ cB n hBocc i hi
    obtain ⟨d, hd⟩ := hocc _ (memX i hi)
    obtain ⟨x1, x2⟩ := frag_X f _ _ _ d hd
    set p := (f (4 * i + 2)).length + (f (4 * i + 4)).length with hpdef
    have hp0 : 0 < p := by
      have := List.length_pos_of_ne_nil (neX i hi)
      omega
    have q1 := facAt_eq x1 hpc e' he'
    have q2 := facAt_eq x2 hpc e' he'
    have hPpos : cB + (∑ j ∈ Finset.range i, (f (4 * j + 2)).length) + e' + 1 = P := by omega
    rw [Nat.add_assoc cB, ← Nat.add_assoc, hPpos] at q1 q2
    have hdiv := key g h r M t P (d + e' + 1) p hgt (by omega) hth (by omega)
      (Dvd.intro _ rfl) (by omega) q1
      (by rw [show d + e' + 1 + p = d + (f (4 * i + 2)).length + (f (4 * i + 4)).length + e' + 1 by
        omega]; exact q2)
    have hTi := hT i hi
    have hXi := hXS i hi
    rcases Nat.lt_or_ge (f (4 * i + 2)).length 2 with hl | hl
    · have hl1 : (f (4 * i + 2)).length = 1 := by
        have := List.length_pos_of_ne_nil (neX i hi)
        omega
      have := Nat.le_of_dvd hp0 hdiv
      omega
    · have h21 := ((rep n g h r M hn hg hg' hr hM hh _ d _ p hp0 (by omega) x1 x2).2.1 hl).2.1
      have hcop : Nat.Coprime 21 (2 ^ (t + 1)) := Nat.Coprime.pow_right _ (by norm_num)
      have := Nat.le_of_dvd hp0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h21 hdiv)
      omega

end K939.AVOID

namespace K939

theorem avoid (n g h r M : ℕ) (hn : 3 ≤ n) (hg : 2 ^ g ≤ n) (hg' : n < 2 ^ (g + 1)) (hr : r = g + 5)
    (hM : M = 8 * n + 1) (hh : 4 * r * n < 2 ^ h) :
    ¬ Occurs (Kf n) (fun j => wsec g h r M (j + 1)) :=
  K939.AVOID.avoid n g h r M hn hg hg' hr hM hh

end K939
end

section
/-! End of section 5.3: an occurrence in the encoded word gives one in the source word. -/

namespace K939.TRANS

open K939

theorem facAt_append {α : Type} {u v : List α} {w : ℕ → α} {i : ℕ} (h : FacAt (u ++ v) w i) :
    FacAt u w i ∧ FacAt v w (i + u.length) := by
  constructor
  · intro j
    have hj := j.2
    have := h ⟨j.1, by rw [List.length_append]; omega⟩
    simp only [List.get_eq_getElem] at this ⊢
    rw [List.getElem_append_left hj] at this
    exact this
  · intro j
    have hj := j.2
    have := h ⟨u.length + j.1, by rw [List.length_append]; omega⟩
    simp only [List.get_eq_getElem] at this ⊢
    rw [List.getElem_append_right (by omega)] at this
    rw [Nat.add_assoc]
    simpa using this

theorem facAt_eq {α : Type} {v : List α} {w : ℕ → α} {i i' : ℕ} (h1 : FacAt v w i) (h2 : FacAt v w i')
    (j : ℕ) (hj : j < v.length) : w (i + j) = w (i' + j) := by
  have e1 := h1 ⟨j, hj⟩
  have e2 := h2 ⟨j, hj⟩
  simp only at e1 e2
  rw [e1, e2]

/-- `⌈x / m⌉`, the index of the first block starting at or after `x` -/
def cl (m x : ℕ) : ℕ := (x + m - 1) / m

theorem cl_spec (m x : ℕ) (hm : 0 < m) : x ≤ m * cl m x ∧ m * cl m x < x + m := by
  unfold cl
  have h1 := Nat.div_add_mod (x + m - 1) m
  have h2 := Nat.mod_lt (x + m - 1) hm
  generalize (x + m - 1) / m = q at h1 ⊢
  generalize (x + m - 1) % m = rr at h1 h2
  constructor <;> omega

theorem cl_eq {m x c : ℕ} (hm : 0 < m) (h1 : x ≤ m * c) (h2 : m * c < x + m) : cl m x = c := by
  unfold cl
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]
    omega
  · rw [Nat.add_mul, one_mul, mul_comm]
    omega

theorem cl_mono {m x x' : ℕ} (h : x ≤ x') : cl m x ≤ cl m x' := by
  unfold cl
  exact Nat.div_le_div_right (by omega)

/-- the output of the interval `[a, a + L)`: `src` on the block starts inside it -/
def out {β : Type} (m : ℕ) (src : ℕ → β) (a L : ℕ) : List β :=
  (List.range' (cl m a) (cl m (a + L) - cl m a)).map src

theorem out_fac {β : Type} (m : ℕ) (src : ℕ → β) (a L : ℕ) : FacAt (out m src a L) src (cl m a) := by
  have e : ∀ (s n k : ℕ) (hk : k < ((List.range' s n).map src).length),
      ((List.range' s n).map src)[k] = src (s + k) := by
    intro s n k hk
    simp [List.getElem_range']
  intro j
  exact (e _ _ j.1 j.2).symm

theorem out_append {β : Type} (m : ℕ) (src : ℕ → β) (a L1 L2 : ℕ) :
    out m src a (L1 + L2) = out m src a L1 ++ out m src (a + L1) L2 := by
  unfold out
  have h1 : cl m a ≤ cl m (a + L1) := cl_mono (Nat.le_add_right a L1)
  have h2 : cl m (a + L1) ≤ cl m (a + L1 + L2) := cl_mono (Nat.le_add_right (a + L1) L2)
  obtain ⟨d1, hd1⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨d2, hd2⟩ := Nat.exists_eq_add_of_le h2
  rw [← List.map_append, ← Nat.add_assoc, hd2, hd1]
  congr 1
  rw [show cl m a + d1 + d2 - cl m a = d1 + d2 by omega, show cl m a + d1 - cl m a = d1 by omega,
    show cl m a + d1 + d2 - (cl m a + d1) = d2 by omega]
  rw [← List.range'_append, Nat.one_mul]

theorem out_ne {β : Type} (m : ℕ) (hm : 0 < m) (src : ℕ → β) (a L : ℕ) (hL : m ≤ L) :
    out m src a L ≠ [] := by
  unfold out
  have s1 := cl_spec m a hm
  have s2 := cl_spec m (a + L) hm
  have hlt : cl m a < cl m (a + L) := by
    by_contra hc
    have := Nat.mul_le_mul_left m (not_lt.mp hc)
    omega
  simp
  omega

/-- Lemma 4: equal factors of length at least `m` have equal outputs -/
theorem lem4 {α β : Type} (m : ℕ) (hm : 0 < m) (y : ℕ → α) (src : ℕ → β) (hW : Win m y src)
    (v : List α) (a a' : ℕ) (hv : m ≤ v.length) (h1 : FacAt v y a) (h2 : FacAt v y a') :
    out m src a v.length = out m src a' v.length := by
  have eqy : ∀ j < v.length, y (a + j) = y (a' + j) := fun j hj => facAt_eq h1 h2 j hj
  obtain ⟨hmod, -⟩ := hW a a' (fun j hj => eqy j (by omega))
  have sa := cl_spec m a hm
  have sa' := cl_spec m a' hm
  have hδ : m * cl m a + a' = m * cl m a' + a := by
    have da := Nat.div_add_mod a m
    have da' := Nat.div_add_mod a' m
    have ra := Nat.mod_lt a hm
    rw [← hmod] at da'
    generalize a % m = ρ at da da' ra
    generalize a / m = qa at da
    generalize a' / m = qa' at da'
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · have e1 : cl m a = qa := cl_eq hm (by omega) (by omega)
      have e2 : cl m a' = qa' := cl_eq hm (by omega) (by omega)
      rw [e1, e2]
      omega
    · have e1 : cl m a = qa + 1 := cl_eq hm (by rw [Nat.mul_add, Nat.mul_one]; omega)
        (by rw [Nat.mul_add, Nat.mul_one]; omega)
      have e2 : cl m a' = qa' + 1 := cl_eq hm (by rw [Nat.mul_add, Nat.mul_one]; omega)
        (by rw [Nat.mul_add, Nat.mul_one]; omega)
      rw [e1, e2, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
  have sc := cl_spec m (a + v.length) hm
  have hAC : cl m a ≤ cl m (a + v.length) := cl_mono (by omega)
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hAC
  rw [hD, Nat.mul_add] at sc
  have hC' : cl m (a' + v.length) = cl m a' + D :=
    cl_eq hm (by rw [Nat.mul_add]; omega) (by rw [Nat.mul_add]; omega)
  have key : ∀ k < D, src (cl m a + k) = src (cl m a' + k) := by
    intro k hk
    have hmk : m * k + m ≤ m * D := by
      have := Nat.mul_le_mul_left m (show k + 1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have wb : ∀ j < m, y (min (m * cl m a + m * k) (a + v.length - m) + j) =
        y (min (m * cl m a + m * k) (a + v.length - m) - a + a' + j) := by
      intro j hj
      have := eqy (min (m * cl m a + m * k) (a + v.length - m) - a + j) (by omega)
      rw [show a + (min (m * cl m a + m * k) (a + v.length - m) - a + j) =
          min (m * cl m a + m * k) (a + v.length - m) + j by omega,
        show a' + (min (m * cl m a + m * k) (a + v.length - m) - a + j) =
          min (m * cl m a + m * k) (a + v.length - m) - a + a' + j by omega] at this
      exact this
    obtain ⟨-, hs⟩ := hW _ _ wb
    have c1 : (min (m * cl m a + m * k) (a + v.length - m) + m - 1) / m = cl m a + k :=
      cl_eq hm (by rw [Nat.mul_add]; omega) (by rw [Nat.mul_add]; omega)
    have c2 : (min (m * cl m a + m * k) (a + v.length - m) - a + a' + m - 1) / m = cl m a' + k :=
      cl_eq hm (by rw [Nat.mul_add]; omega) (by rw [Nat.mul_add]; omega)
    rw [c1, c2] at hs
    exact hs
  unfold out
  rw [hC', hD, show cl m a + D - cl m a = D by omega, show cl m a' + D - cl m a' = D by omega]
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range']
    simp only [List.length_map, List.length_range'] at hk1
    simpa using key k hk1

theorem len_ge {α : Type} (f : ℕ → List α) (l : List ℕ) (h : ∀ z ∈ l, f z ≠ []) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := List.length_pos_of_ne_nil (h z (by simp))
    have h2 := ih (fun z' hz' => h z' (by simp [hz']))
    omega

theorem occ_var {α : Type} (W : ℕ → List α) (y : ℕ → α) (x : ℕ) :
    ∀ (Q : List ℕ) (c : ℕ), x ∈ Q → FacAt (Q.flatMap W) y c → ∃ c', FacAt (W x) y c' := by
  intro Q
  induction Q with
  | nil => intro c hx; simp at hx
  | cons z Q ih =>
    intro c hx hc
    rw [List.flatMap_cons] at hc
    obtain ⟨h1, h2⟩ := facAt_append hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨c, h1⟩
    · exact ih _ hx' h2

theorem trans {α β : Type} (F : List (List ℕ)) (m : ℕ) (hm : 0 < m) (y : ℕ → α) (src : ℕ → β)
    (hW : Win m y src) (h : Occurs (Fm m F) y) : Occurs F src := by
  classical
  obtain ⟨f, hne, hocc⟩ := h
  have hfrag : ∀ P : List ℕ, (P.flatMap fun x => (List.range m).map fun j => m * x + j).flatMap f =
      P.flatMap (fun x => ((List.range m).map fun j => m * x + j).flatMap f) := by
    intro P
    induction P with
    | nil => simp
    | cons x P ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
  have hmemF : ∀ P ∈ F, (P.flatMap fun x => (List.range m).map fun j => m * x + j) ∈ Fm m F := by
    intro P hP
    unfold Fm
    exact List.mem_map_of_mem hP
  have hWlen : ∀ P ∈ F, ∀ x ∈ P, m ≤ (((List.range m).map fun j => m * x + j).flatMap f).length := by
    intro P hP x hx
    have := len_ge f ((List.range m).map fun j => m * x + j) (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact hne _ (hmemF P hP) _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨j, hj, rfl⟩⟩))
    simpa using this
  have hocc' : ∀ P ∈ F, IsFac (P.flatMap (fun x => ((List.range m).map fun j => m * x + j).flatMap f)) y :=
    fun P hP => by rw [← hfrag]; exact hocc _ (hmemF P hP)
  generalize hWd : (fun x => ((List.range m).map fun j => m * x + j).flatMap f) = W at hocc'
  have hWlen' : ∀ P ∈ F, ∀ x ∈ P, m ≤ (W x).length := by
    intro P hP x hx
    rw [← hWd]
    exact hWlen P hP x hx
  have hg : ∀ x c, m ≤ (W x).length → FacAt (W x) y c →
      (if hx : ∃ c, FacAt (W x) y c then out m src hx.choose (W x).length else []) =
        out m src c (W x).length := by
    intro x c hl hc
    have hx : ∃ c, FacAt (W x) y c := ⟨c, hc⟩
    rw [dif_pos hx]
    exact lem4 m hm y src hW (W x) _ _ hl hx.choose_spec hc
  have hind : ∀ Q : List ℕ, (∀ x ∈ Q, m ≤ (W x).length) → ∀ c, FacAt (Q.flatMap W) y c →
      Q.flatMap (fun x => if hx : ∃ c, FacAt (W x) y c then out m src hx.choose (W x).length else []) =
        out m src c (Q.flatMap W).length := by
    intro Q
    induction Q with
    | nil => intro _ c _; simp [out]
    | cons x Q ih =>
      intro hl c hc
      rw [List.flatMap_cons] at hc
      obtain ⟨h1, h2⟩ := facAt_append hc
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, out_append,
        hg x c (hl x (by simp)) h1, ih (fun z hz => hl z (by simp [hz])) _ h2]
  refine ⟨fun x => if hx : ∃ c, FacAt (W x) y c then out m src hx.choose (W x).length else [], ?_, ?_⟩
  · intro P hP x hx
    obtain ⟨c, hc⟩ := hocc' P hP
    obtain ⟨c', hc'⟩ := occ_var W y x P c hx hc
    show (if hx : ∃ c, FacAt (W x) y c then out m src hx.choose (W x).length else []) ≠ []
    rw [hg x c' (hWlen' P hP x hx) hc']
    exact out_ne m hm src c' _ (hWlen' P hP x hx)
  · intro P hP
    obtain ⟨c, hc⟩ := hocc' P hP
    rw [hind P (hWlen' P hP) c hc]
    exact ⟨_, out_fac m src c _⟩

end K939.TRANS

namespace K939

theorem trans {α β : Type} (F : List (List ℕ)) (m : ℕ) (hm : 0 < m) (y : ℕ → α) (src : ℕ → β)
    (hW : Win m y src) (h : Occurs (Fm m F) y) : Occurs F src :=
  K939.TRANS.trans F m hm y src hW h

end K939
end

section
/-! The chosen parameters. -/

namespace K939.GLUE

theorem bw_lt (r M j : ℕ) : bw r M j < 3 := by
  unfold bw
  split
  · norm_num
  · have := Nat.mod_lt (j / r % M / 2 ^ (r - 1 - j % r)) (show 0 < 2 by norm_num)
    omega

theorem wsec_odd (g h r M i : ℕ) (hi : i % 2 = 1) : wsec g h r M i < 63 := by
  unfold wsec
  rw [if_pos hi]
  have h1 := Nat.mod_lt i (show 0 < 21 by norm_num)
  have h2 := bw_lt r M ((i - 1) / 2)
  omega

theorem wsec_even (g h r M i : ℕ) (hi : i % 2 = 0) :
    64 ≤ wsec g h r M i ∧ wsec g h r M i < 68 + (h - g) := by
  unfold wsec
  rw [if_neg (by omega)]
  have h2 := Nat.mod_lt (padicValNat 2 i) (show 0 < 2 by norm_num)
  split
  · omega
  · split <;> omega

theorem src_odd (K j : ℕ) (hj : (j + 1) % 2 = 1) : src0 K j < 63 := wsec_odd _ _ _ _ _ hj

theorem src_even (K j : ℕ) (hj : (j + 1) % 2 = 0) : 64 ≤ src0 K j ∧ src0 K j < K + 73 := by
  have := wsec_even (g0 K) (h0 K) (r0 K) (M0 K) (j + 1) hj
  have e : h0 K - g0 K = K + 5 := by unfold h0; omega
  unfold src0
  omega

theorem encN_lt (aC dC : ℕ → ℕ) (p : ℕ) : encN 6 s0 l0 aC dC p < 6 := by
  unfold encN dig
  split_ifs <;> first | exact Nat.mod_lt _ (by norm_num) | norm_num

end K939.GLUE

namespace K939
open GLUE

theorem params0 (K : ℕ) (hK : 1 ≤ K) : 3 ≤ n0 K ∧ 2 ^ g0 K ≤ n0 K ∧ n0 K < 2 ^ (g0 K + 1) ∧
    r0 K = g0 K + 5 ∧ M0 K = 8 * n0 K + 1 ∧ 4 * r0 K * n0 K < 2 ^ h0 K := by
  have hT : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hg : g0 K = 4 * 2 ^ K := by unfold g0; rw [pow_add]; ring
  have hN : 1 ≤ 2 ^ g0 K := Nat.one_le_two_pow
  have hn : n0 K = 2 ^ g0 K := rfl
  refine ⟨?_, le_of_eq hn.symm, ?_, rfl, rfl, ?_⟩
  · rw [hn]
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g0 K := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [hn]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have e : 2 ^ h0 K = 2 ^ g0 K * (32 * 2 ^ K) := by
      unfold h0
      rw [pow_add, pow_add]
      ring
    rw [e, hn]
    unfold r0
    rw [hg]
    rw [hg] at hN
    nlinarith

theorem low0 (K : ℕ) : 2 ^ (4 * 2 ^ K) ≤ n0 K := by
  refine le_of_eq ?_
  unfold n0 g0
  congr 1
  rw [pow_add]
  ring

theorem win0 (K : ℕ) (hK : K + 10 ≤ 6 ^ (s0 * l0)) : Win m0 (y6 K) (src0 K) := by
  have hA : ∀ j, aC0 K j < 6 ^ s0 := by
    intro j
    have h6 : 63 < 6 ^ s0 := by unfold s0; norm_num
    unfold aC0
    split
    · exact (src_odd K j (by assumption)).trans h6
    · exact h6
  have hD : ∀ j, dC0 K j < 6 ^ (s0 * l0) := by
    intro j
    unfold dC0
    split
    · have := src_even K j (by assumption)
      omega
    · have := src_even K (j + 1) (by omega)
      omega
  have hDD : ∀ j, aC0 K (j + 1) = 63 → dC0 K j = dC0 K (j + 1) := by
    intro j h
    unfold aC0 at h
    split at h
    · have := src_odd K (j + 1) (by assumption)
      omega
    · unfold dC0
      rw [if_neg (by omega), if_pos (by omega)]
  have hsrc : ∀ j j', aC0 K j = aC0 K j' → (aC0 K j = 63 → dC0 K j = dC0 K j') →
      src0 K j = src0 K j' := by
    intro j j' h1 h2
    unfold aC0 at h1 h2
    unfold dC0 at h2
    by_cases hj : (j + 1) % 2 = 1 <;> by_cases hj' : (j' + 1) % 2 = 1
    · rwa [if_pos hj, if_pos hj'] at h1
    · rw [if_pos hj, if_neg hj'] at h1
      have := src_odd K j hj
      omega
    · rw [if_neg hj, if_pos hj'] at h1
      have := src_odd K j' hj'
      omega
    · rw [if_neg hj] at h2
      rw [if_pos (by omega), if_pos (by omega)] at h2
      have e1 := src_even K j (by omega)
      have e2 := src_even K j' (by omega)
      have := h2 rfl
      omega
  have hw := enc_win 6 s0 l0 63 (aC0 K) (dC0 K) (src0 K) (by norm_num) (by unfold s0; norm_num)
    (by unfold l0; norm_num) hA hD hDD hsrc
  intro a a' h
  have hm : bm s0 l0 = m0 := rfl
  rw [hm] at hw
  refine hw a a' fun j hj => ?_
  have := congrArg Fin.val (h j hj)
  simp only [y6] at this
  rwa [Nat.mod_eq_of_lt (encN_lt _ _ _), Nat.mod_eq_of_lt (encN_lt _ _ _)] at this

end K939
end

/-! The pattern `u0 K` is avoidable over 6 letters and not over 5. -/
namespace K939

theorem mainK (K : ℕ) (hK1 : 1 ≤ K) (hK5 : 5 ^ m0 ≤ K) (hK6 : K + 10 ≤ 6 ^ (s0 * l0)) :
    ∃ u : List ℕ, OMA.S_mo_93997.Avoidable u 6 ∧ ¬ OMA.S_mo_93997.Avoidable u 5 := by
  refine ⟨u0 K, ⟨y6 K, fun h hne hf => ?_⟩, ?_⟩
  · have h1 : Occurs (Fm m0 (Kf (n0 K))) (y6 K) := pat1 _ (y6 K) h hne hf
    have h2 : Occurs (Kf (n0 K)) (src0 K) := K939.TRANS.trans _ m0 (by norm_num [m0]) (y6 K) (src0 K) (win0 K hK6) h1
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := params0 K hK1
    exact K939.AVOID.avoid (n0 K) (g0 K) (h0 K) (r0 K) (M0 K) p1 p2 p3 p4 p5 p6 h2
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy⟩ := rec_word w
    have hc : Fintype.card (Fin m0 → Fin 5) ≤ K := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact hK5
    have h1 : Occurs (Kf (n0 K)) (blocks m0 y) := low (blocks m0 y) K (n0 K) hK1 hc (low0 K)
    have h2 : Occurs (Fm m0 (Kf (n0 K))) y := block_occ _ m0 (by norm_num [m0]) y h1
    obtain ⟨h, hne, hf⟩ := pat2 _ y w h2 hy
    exact hw h hne hf

theorem big0 : 1 ≤ K0 ∧ 5 ^ m0 ≤ K0 ∧ K0 + 10 ≤ 6 ^ (s0 * l0) := by
  unfold K0 m0 s0 l0
  exact ⟨Nat.one_le_pow _ _ (by norm_num), le_refl _, by decide +kernel⟩

theorem main_reg : type_of% @OMA.S_mo_93997.main :=
  mainK K0 big0.1 big0.2.1 big0.2.2

end K939

theorem OMA.solution : type_of% @OMA.S_mo_93997.main := K939.main_reg
