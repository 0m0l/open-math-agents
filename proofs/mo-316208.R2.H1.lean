import OMAReductions.R_mo_316208_R2
import Mathlib

/-! Integer certificates for `mo-316208.R2.H1` (`29 ≤ n ≤ 256`).

Everything below up to `small'` is copied unchanged from the merged proof
`proofs/mo-316208.R2.H2.lean` on main (Sun's balanced-path construction and its checked
certificates by @1-LuoChen, OEIS A322099, PR #268020, with the memory-saving decoder of
@Valdemar1703), restricted to the low and middle ranges (`8 ≤ n ≤ 419`). The denominator is
`ReciprocalCut.scale l`, the least positive number cleared by every gap of the path, as in the
same merged file; `scaled_path` from the reduction turns the zero rational sum into a zero
integer sum. -/

namespace OMA.P_mo_316208_R2_H1

/-!
The balanced-path construction and its checked certificates below are
by @1-LuoChen, OEIS A322099, PR #268020. We retain the list construction
and omit the final conversion to an oriented permutation of Fin n.
We also adopt the memory-saving suggestion in @Valdemar1703's description
of https://github.com/lefttosolve2/open-math-agents/pull/276988, putting
the 168 decoder checks in a single proof. All use kernel reduction.

The new part after the construction proves that a single path-dependent
denominator suffices at every nontrivial cut. It is the least positive
scale clearing the path's nonzero gaps. The argument works with any
duplicate-free list of labels.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d18b541c4211dd8819ca4410d7dd73db2ff89b90/proofs/oeis-a322099.lean#L30-L2227 (via LTS Wiki)
/- Base -/
section

namespace Sun

def wt (a b : ℕ) : ℚ := 1 / ((a : ℚ) ^ 2 - (b : ℚ) ^ 2)

def cost : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: l => wt a b + cost (b :: l)

def ends (p : List ℕ) : ℕ × ℕ := (p.headD 0, p.getLastD 0)

def total (ps : List (List ℕ)) : ℚ := (ps.map cost).sum

def links : List (ℕ × ℕ) → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: l => wt a.2 b.1 + links (b :: l)

def low (b : ℕ) : List ℕ := List.range' 1 b ++ List.range' (b+421) 420

def Good (n : ℕ) : Prop := ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ cost l = 0

def Up (b T : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∃ ps : List (List ℕ), (∀ p ∈ ps, p ≠ []) ∧
    (low b ++ ps.flatten).Perm (List.range' 1 (b+2940+3360*T)) ∧
    (ps.map ends).Perm (P.map (fun xy => (b+xy.1,b+xy.2))) ∧ total ps = 0

def Down (b : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∃ l : List (ℕ × ℕ), l.Perm ((low b).map (fun x => (x,x)) ++
    P.map (fun xy => (b+xy.1,b+xy.2))) ∧ links l = 0

end Sun

end

/- Weights -/
section

namespace Sun

def sweight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w::ws, m => w * (m%2) + sweight ws (m/2)

def ones (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + b * ones b n

def scatter (k mask : ℕ) : ℕ :=
  (mask * ones (2^k) k) &&& ones (2^(k+1)) k

def packFrom (k : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, w::ws => w * (2^(k+1))^(k-i) + packFrom k (i+1) ws

def weightTable (k : ℕ) (ws : List ℕ) : ℕ := packFrom k 0 ws

def fastWeight (k table mask : ℕ) : ℕ :=
  (table * scatter k mask / (2^(k+1))^k) % (2^(k+1))

end Sun

end

/- Subset -/
section

namespace Sun.Subset

def fillBits (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | w::ws =>
    let b := fillBits m ws
    if m = 0 then b ||| (b <<< w)
    else
      let t := w % m
      ((b ||| (b <<< t)) ||| (b >>> (m-t))) &&& ((1 <<< m)-1)

def full (m : ℕ) (ws : List ℕ) : Bool := fillBits m ws == (1 <<< m)-1

def segment (a b : ℕ) (ws : List ℕ) : Bool :=
  (((fillBits 0 ws) >>> a) &&& ((1 <<< (b+1-a))-1)) == (1 <<< (b+1-a))-1

end Sun.Subset

namespace Sun.Subset

def represented (ws : List ℕ) (z : ℕ) := ∃ mask, sweight ws mask = z

def Covers (ws : List ℕ) (a b : ℕ) :=
  ∀ z, a ≤ z → z ≤ b → represented ws z

theorem skip (w : ℕ) {ws : List ℕ} {z : ℕ} (h : represented ws z) : represented (w::ws) z := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨2*m, by rw [sweight, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide), mul_zero, zero_add]⟩

theorem take (w : ℕ) {ws : List ℕ} {z : ℕ} (h : represented ws z) :
    represented (w::ws) (w+z) := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨1+2*m, by rw [sweight, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (by decide : 1<2), Nat.mod_eq_of_lt (by decide : 1<2), mul_one, zero_add]⟩

theorem bound {ws : List ℕ} {z : ℕ} (h : represented ws z) : z ≤ ws.sum := by
  obtain ⟨mask,rfl⟩ := h
  induction ws generalizing mask with
  | nil => simp [sweight]
  | cons w ws ih =>
    rw [sweight, List.sum_cons]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left w (show mask%2 ≤ 1 by omega)) (ih _)

theorem join {ws ys : List ℕ} {x y : ℕ} (h : represented ws x) (g : represented ys y) (m : ℕ) :
    represented ((ws.map (m * ·)) ++ ys) (m*x + y) := by
  obtain ⟨mask,rfl⟩ := h
  induction ws generalizing mask with
  | nil => simpa [sweight] using g
  | cons w ws ih =>
    simp only [sweight, List.map_cons, List.cons_append, mul_add]
    rcases show mask%2=0 ∨ mask%2=1 by omega with he|he
    · rw [he, mul_zero, mul_zero, zero_add]
      exact skip _ (ih _)
    · rw [he, mul_one, add_assoc]
      exact take _ (ih _)

theorem fill_spec (m : ℕ) (ws : List ℕ) (i : ℕ) (h : (fillBits m ws).testBit i = true) :
    ∃ z, represented ws z ∧ z%m = i%m := by
  induction ws generalizing i with
  | nil =>
    have h0 : i = 0 := by
      rw [fillBits, ← pow_zero (2:ℕ), Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.symm
    subst i
    exact ⟨0,⟨0,rfl⟩,rfl⟩
  | cons w ws ih =>
    by_cases hm : m=0
    · subst m
      simp only [fillBits, if_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h|⟨hl,h⟩
      · obtain ⟨z,hz,he⟩ := ih i h
        exact ⟨z, skip w hz, he⟩
      · obtain ⟨z,hz,he⟩ := ih (i-w) h
        exact ⟨w+z,take w hz,by simp only [Nat.mod_zero] at *; omega⟩
    · simp only [fillBits, if_neg hm, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or,
        Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, decide_eq_true_eq] at h
      rcases h.1 with (h|⟨hl,h⟩)|h
      · obtain ⟨z,hz,he⟩ := ih i h
        exact ⟨z,skip w hz,he⟩
      · obtain ⟨z,hz,he⟩ := ih _ h
        refine ⟨w+z,take w hz,?_⟩
        rw [Nat.add_mod, he, Nat.add_mod_mod, Nat.add_sub_of_le hl]
      · obtain ⟨z,hz,he⟩ := ih _ h
        have hle : w%m ≤ m := (Nat.mod_lt _ (by omega : 0 < m)).le
        refine ⟨w+z,take w hz,?_⟩
        rw [Nat.add_mod, he, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le hle,
          Nat.add_mod_left]

theorem base_cover {a b : ℕ} {ws : List ℕ} (h : segment a b ws = true) : Covers ws a b := by
  simp only [segment, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at h
  intro z ha hb
  have ht := congrArg (fun t => Nat.testBit t (z-a)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le ha, decide_eq_true (show z-a < b+1-a by omega), Bool.and_true] at ht
  obtain ⟨x,hx,he⟩ := fill_spec 0 ws z ht
  simp only [Nat.mod_zero] at he
  exact he ▸ hx

theorem extend_cover {m a b : ℕ} {ws ys : List ℕ} (hm : 0 < m) (hc : Covers ws a b)
    (h : full m ys = true) :
    Covers ((ws.map (m * ·)) ++ ys) (m*a+ys.sum) (m*b) := by
  intro z hlo hhi
  have ht : (fillBits m ys).testBit (z%m) = true := by
    simp only [full, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at h
    rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt _ hm)]
  obtain ⟨y,hy,he⟩ := fill_spec m ys (z%m) ht
  rw [Nat.mod_mod] at he
  have hy' := bound hy
  let x := z/m - y/m
  have hxy : m*x+y = z := by
    unfold x
    rw [Nat.mul_sub]
    have hz := Nat.mod_add_div z m
    have hv := Nat.mod_add_div y m
    omega
  have h1 : a ≤ x := Nat.le_of_mul_le_mul_left (show m*a ≤ m*x by omega) hm
  have h2 : x ≤ b := Nat.le_of_mul_le_mul_left (show m*x ≤ m*b by omega) hm
  rw [← hxy]
  exact join (hc x h1 h2) hy m

inductive Layers where
  | base (a b : ℕ) (ws : List ℕ)
  | add (m : ℕ) (ys : List ℕ) (rest : Layers)

def Layers.lo : Layers → ℕ
  | .base a _ _ => a
  | .add m ys rest => m*rest.lo + ys.sum

def Layers.hi : Layers → ℕ
  | .base _ b _ => b
  | .add m _ rest => m*rest.hi

def Layers.weights : Layers → List ℕ
  | .base _ _ ws => ws
  | .add m ys rest => rest.weights.map (m * ·) ++ ys

def Layers.check : Layers → Bool
  | .base a b ws => segment a b ws
  | .add m ys rest => (0 < m : Bool) && full m ys && rest.check

theorem Layers.spec (q : Layers) (h : q.check = true) : Covers q.weights q.lo q.hi := by
  induction q with
  | base a b ws => exact base_cover h
  | add m ys rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact extend_cover h.1.1 (ih h.2) h.1.2

end Sun.Subset
end

/- Switch -/
section

namespace Sun

structure Switch where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  w : ℕ
  deriving DecidableEq, Repr

def Switch.val (s : Switch) : ℚ :=
  wt s.a s.b + wt s.b s.c + wt s.c s.d

def Switch.valid (D : ℕ) (s : Switch) : Prop :=
  wt s.a s.c + wt s.c s.b + wt s.b s.d = s.val + (s.w : ℚ) / D

def Switch.diag (s : Switch) : List (ℕ × ℕ) :=
  [(s.a,s.a), (s.b,s.b), (s.c,s.c), (s.d,s.d)]

def Switch.pick (s : Switch) (mask : ℕ) : List (ℕ × ℕ) :=
  if mask % 2 = 0 then s.diag else
    [(s.a,s.a), (s.c,s.c), (s.b,s.b), (s.d,s.d)]

theorem Switch.pick_perm (s : Switch) (m : ℕ) : (s.pick m).Perm s.diag := by
  unfold pick
  split
  · exact .refl _
  · exact List.Perm.cons _ (.swap _ _ _)

theorem switch_links (u v : List (ℕ × ℕ)) (a b c d : ℕ) :
    links (u ++ (a,a) :: (b,b) :: (c,c) :: (d,d) :: v) =
    links (u ++ (a,d) :: v) + (wt a b + wt b c + wt c d) := by
  induction u with
  | nil => cases v <;> simp [links] <;> abel
  | cons x xs ih =>
    cases xs with
    | nil => cases v <;> simp [links] <;> abel
    | cons y ys =>
      simp only [List.cons_append, links] at ih ⊢
      rw [ih]
      abel

theorem Switch.pick_links (D : ℕ) (s : Switch) (m : ℕ)
    (h : Switch.valid D s) (u v : List (ℕ × ℕ)) :
    links (u ++ (s.pick m ++ v)) =
    links (u ++ (s.a,s.d) :: v) + s.val + ((s.w * (m % 2) : ℕ) : ℚ) / D := by
  unfold pick
  split
  next hm =>
    simp only [diag, List.cons_append, List.nil_append, switch_links, hm, mul_zero,
      Nat.cast_zero, zero_div, add_zero]
    rfl
  next hm =>
    have hm' : m % 2 = 1 := by omega
    simp only [List.cons_append, List.nil_append, switch_links, hm', mul_one,
      show wt s.a s.c + wt s.c s.b + wt s.b s.d = _ from h, add_assoc]

theorem applySwitch (D : ℕ) (V : List (ℕ × ℕ)) (fs : List Switch) (mask : ℕ)
    (hs : ∀ s ∈ fs, Switch.valid D s) (p : List (ℕ × ℕ))
    (hp : p.Perm ((fs.map fun s => (s.a,s.d)) ++ V))
    (hz : links p + (fs.map Switch.val).sum + (sweight (fs.map Switch.w) mask : ℚ) / D = 0) :
    ∃ l : List (ℕ × ℕ),
      l.Perm ((fs.flatMap fun s => [(s.a,s.a),(s.b,s.b),(s.c,s.c),(s.d,s.d)]) ++ V) ∧
      links l = 0 := by
  change ∃ l, List.Perm l (fs.flatMap Switch.diag ++ V) ∧ links l = 0
  induction fs generalizing V mask p with
  | nil =>
    exact ⟨p, by simpa using hp, by simpa [sweight] using hz⟩
  | cons s fs ih =>
    have hs₀ := hs s (by simp)
    have hs₁ : ∀ r ∈ fs, Switch.valid D r := fun r hr => hs r (by simp [hr])
    have hm : (s.a,s.d) ∈ p := hp.mem_iff.mpr (by simp)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hm
    have hrest : (u ++ v).Perm ((fs.map fun r => (r.a,r.d)) ++ V) :=
      (List.perm_middle.symm.trans hp).cons_inv
    have hperm : (u ++ (s.pick mask ++ v)).Perm
        ((fs.map fun r => (r.a,r.d)) ++ (s.pick mask ++ V)) :=
      (List.perm_append_comm_assoc _ _ _).trans
        ((hrest.append_left _).trans (List.perm_append_comm_assoc _ _ _))
    have hz' : links (u ++ (s.pick mask ++ v)) + (fs.map Switch.val).sum +
        (sweight (fs.map Switch.w) (mask/2) : ℚ) / D = 0 := by
      rw [Switch.pick_links D s mask hs₀]
      simp only [List.map_cons, List.sum_cons, sweight, Nat.cast_add, add_div] at hz
      exact Eq.trans (by abel) hz
    obtain ⟨q, hq, hqz⟩ := ih _ _ hs₁ _ hperm hz'
    refine ⟨q, ?_, hqz⟩
    rw [List.flatMap_cons, List.append_assoc]
    exact hq.trans ((List.perm_append_comm_assoc _ _ _).trans
      ((s.pick_perm mask).append_right _))

end Sun
end

/- SmallSlim -/
section


/- Finite witnesses. The smallest cases have a direct base-256 encoding.
   Higher cases use two paths of four-letter switches and singleton labels.
   At each step the path A B C D is changed to A [n+1] C B D. The four
   pieces are kept nonempty; checking the three retired and four new edges
   therefore suffices to update the weight. The packed data carries only
   the three cut locations. Subset sums supply all correction choices. No search occurs in this proof. -/
namespace Sun.Low

def bitset : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bitset xs

theorem bitset_spec (xs : List ℕ) (i : ℕ) : (bitset xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitset]
  | cons x xs ih => simp only [bitset, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]; rw [eq_comm (a:=x)]

theorem bitset_perm (xs : List ℕ) (n : ℕ) (hl : xs.length = n)
    (hb : (bitset xs ||| 1) = 2^(n+1)-1) : xs.Perm (List.range' 1 n) := by
  have hs : List.range' 1 n ⊆ xs := by
    intro x hx
    have h1 : x ≠ 0 := by simp only [List.mem_range'] at hx; omega
    have h2 : x < n+1 := by simp only [List.mem_range'] at hx; omega
    apply (bitset_spec _ _).mp
    have hxx := Nat.testBit_two_pow_sub_one (n+1) x
    rw [← hb] at hxx
    have h0 : (1 : ℕ).testBit x = false := by simpa only [pow_zero] using Nat.testBit_two_pow_of_ne (Ne.symm h1)
    simpa [Nat.testBit_or, h0, h2] using hxx
  exact (((List.nodup_range' 1 (by decide)).subperm hs).perm_of_length_le (by simp [hl])).symm

def delta (a b : ℕ) := a*a - b*b + (b*b - a*a)

def valid (D a b : ℕ) : Bool := D % delta a b == 0

def tariff (D a b : ℕ) : ℕ :=
  if b ≤ a then D + D/(a*a-b*b) else D - D/(b*b-a*a)

theorem tariff_spec {D a b : ℕ} (hD : D ≠ 0) (h : valid D a b = true) :
    (tariff D a b : ℚ) = D + D * wt a b := by
  simp only [valid, beq_iff_eq] at h
  have hh : D / delta a b * delta a b = D := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  have hn : delta a b ≠ 0 := by intro hx; rw [hx, mul_zero] at hh; exact hD hh.symm
  have hq : ((D / delta a b : ℕ) : ℚ) = (D : ℚ) / delta a b := by
    apply (eq_div_iff (by exact_mod_cast hn)).mpr
    exact_mod_cast hh
  unfold wt tariff
  split
  next hab =>
    have hle := Nat.mul_le_mul hab hab
    simp only [delta, Nat.sub_eq_zero_of_le hle, add_zero] at hq hn
    rw [Nat.cast_add, hq, Nat.cast_sub hle]
    push_cast
    rw [sq, sq, ← mul_div_assoc, mul_one]
  next hab =>
    have hle := Nat.mul_le_mul (le_of_not_ge hab) (le_of_not_ge hab)
    simp only [delta, Nat.sub_eq_zero_of_le hle, zero_add] at hq hn
    rw [Nat.cast_sub (Nat.div_le_self _ _), hq, Nat.cast_sub hle]
    push_cast
    rw [sq, sq, ← mul_div_assoc, mul_one, ← neg_sub ((b:ℚ)*b), div_neg, sub_eq_add_neg]

def goodEdges (D : ℕ) : List ℕ → Bool
  | a :: b :: tail => valid D a b && goodEdges D (b :: tail)
  | _ => true

def charges (D : ℕ) : List ℕ → ℕ
  | a :: b :: tail => tariff D a b + charges D (b :: tail)
  | _ => D

theorem charges_spec {D : ℕ} (hD : D ≠ 0) (xs : List ℕ) (hx : xs ≠ [])
    (h : goodEdges D xs = true) :
    (charges D xs : ℚ) = (xs.length : ℚ) * D + D * cost xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [charges, cost]
    | cons b xs =>
      simp only [goodEdges, Bool.and_eq_true] at h
      rw [charges, Nat.cast_add, tariff_spec hD h.1, ih (by simp) h.2, cost]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

def digits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, v => v % base :: digits base n (v / base)

theorem digits_length (B n v : ℕ) : (digits B n v).length = n := by
  induction n generalizing v <;> simp_all [digits]

def tinyD : ℕ := 3632428800

def tinyTest (n v : ℕ) : Bool :=
  let p := digits 256 n v
  ((bitset p ||| 1) == 2^(n+1)-1) && goodEdges tinyD p && (charges tinyD p == n*tinyD)

theorem tiny_spec (n v : ℕ) (hn : 0 < n) (h : tinyTest n v = true) : Good n := by
  simp only [tinyTest, Bool.and_eq_true, beq_iff_eq] at h
  have hl := digits_length 256 n v
  have hD : tinyD ≠ 0 := by decide
  refine ⟨_, bitset_perm _ _ hl h.1.1, ?_⟩
  have he := charges_spec hD _ (List.ne_nil_of_length_pos (by rw [hl]; exact hn)) h.1.2
  rw [hl, h.2, Nat.cast_mul] at he
  exact (mul_eq_zero.mp (add_left_cancel (show (n : ℚ) * tinyD +
    (tinyD:ℚ) * cost (digits 256 n v) = (n : ℚ) * tinyD + 0 by rw [← he, add_zero]))).resolve_left
      (by exact_mod_cast hD)

def batch : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x::xs => tinyTest a x && batch (a+1) xs

theorem batch_spec (a : ℕ) (xs : List ℕ) (h : batch a xs = true)
    (n : ℕ) (hp : 0 < n) (ha : a ≤ n) (hb : n < a + xs.length) : Good n := by
  induction xs generalizing a with
  | nil => simp at hb; omega
  | cons v xs ih =>
    simp only [batch, Bool.and_eq_true] at h
    simp only [List.length_cons] at hb
    by_cases hna : n = a
    · exact hna.symm ▸ tiny_spec a v (by omega) h.1
    · exact ih _ h.2 (by omega) (by omega)

end Sun.Low

namespace Sun.Low

abbrev Pt := ℕ × ℕ
abbrev P := List Pt

def W : ℕ := 8192
def B : ℕ := 67108864
def code (x : Pt) : ℕ := x.1 + W * x.2
def packed : P → ℕ
  | [] => 0
  | x::xs => code x + B * packed xs

def smallFields (p : P) := ∀ x ∈ p, x.1 < W ∧ x.2 < W

theorem packed_append (p q : P) :
    packed (p ++ q) = packed p + B^p.length * packed q := by
  induction p with
  | nil => simp [packed]
  | cons x p ih =>
    rw [List.cons_append, packed, packed, ih, List.length_cons, pow_succ]; ring

theorem code_lt (x : Pt) (h : x.1 < W ∧ x.2 < W) : code x < B := by
  unfold code W B
  unfold W at h
  omega

theorem packed_lt {p : P} (h : smallFields p) : packed p < B^p.length := by
  induction p with
  | nil => simp [packed]
  | cons x p ih =>
    have hx := code_lt x (h x (by simp))
    specialize ih (fun y hy => h y (by simp [hy]))
    rw [packed, List.length_cons, pow_succ']
    exact (Nat.add_lt_add_right hx _).trans_le
      (by rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih)

theorem restrict_left {p q : P} (h : smallFields (p++q)) : smallFields p :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem restrict_right {p q : P} (h : smallFields (p++q)) : smallFields q :=
  fun x hx => h x (List.mem_append_right _ hx)

def cut (i z : ℕ) : ℕ × ℕ := (z % B^i, z / B^i)

theorem cut_spec {p : P} (h : smallFields p) (q : P) :
    cut p.length (packed (p++q)) = (packed p, packed q) := by
  have ht := packed_lt h
  rw [cut, packed_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ (by unfold B; positivity), Nat.div_eq_of_lt ht, zero_add]

def first (z : ℕ) := z % W
def last (i z : ℕ) := z / B^(i-1) / W

theorem first_spec {p : P} (h : smallFields p) (h₁ : p ≠ []) :
    first (packed p) = (p.headD (0,0)).1 := by
  cases p with
  | nil => contradiction
  | cons x xs =>
    have hx := (h x (by simp)).1
    change (x.1 + W * x.2 + W * W * packed xs) % W = x.1
    rw [mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem last_spec {p : P} (h : smallFields p) (h₁ : p ≠ []) :
    last p.length (packed p) = (p.getLastD (0,0)).2 := by
  let x := p.getLast h₁
  let t := p.dropLast
  have he : t ++ [x] = p := List.dropLast_concat_getLast h₁
  rw [← he] at h ⊢
  have ht := packed_lt (restrict_left h)
  have hx := (h x (by simp)).1
  rw [last, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      packed_append, Nat.add_mul_div_left _ _ (by unfold B; positivity), Nat.div_eq_of_lt ht,
      zero_add, packed, packed, mul_zero, add_zero, code, Nat.add_mul_div_left _ _ (by decide : 0<W),
      Nat.div_eq_of_lt hx, zero_add, List.getLastD_concat]

def pieces (z i j k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, t) := cut i z
  let (b, u) := cut (j-i) t
  let (c, d) := cut (k-j) u
  (a,b,c,d)

theorem pieces_spec (a b c d : P) (h : smallFields (a++(b++(c++d)))) :
    pieces (packed (a++(b++(c++d)))) a.length (a.length+b.length) (a.length+b.length+c.length)
      = (packed a, packed b, packed c, packed d) := by
  simp only [pieces, Nat.add_sub_cancel_left, cut_spec (restrict_left h),
    cut_spec (restrict_left (restrict_right h)),
    cut_spec (restrict_left (restrict_right (restrict_right h)))]

def changeCode (z n i j k : ℕ) : ℕ :=
  let (a,b,c,d) := pieces z i j k
  a + B^i * (code (n,n) + B * (c + B^(k-j) * (b + B^(j-i) * d)))

def rearr (a b c d : P) (n : ℕ) := a ++ ((n,n) :: (c ++ (b ++ d)))

theorem changeCode_spec (a b c d : P) (n : ℕ) (h : smallFields (a++(b++(c++d)))) :
    changeCode (packed (a++(b++(c++d)))) n a.length (a.length+b.length)
      (a.length+b.length+c.length) = packed (rearr a b c d n) := by
  simp only [changeCode, pieces_spec a b c d h, Nat.add_sub_cancel_left]
  simp only [rearr, packed_append, packed]

theorem rearr_perm (a b c d : P) (n : ℕ) :
    (rearr a b c d n).Perm ((n,n) :: (a++(b++(c++d)))) := by
  exact List.perm_middle.trans ((List.perm_append_comm_assoc c b d).append_left a |>.cons _)

theorem links_append {p q : P} (hp : p ≠ []) (hq : q ≠ []) :
    links (p ++ q) = links p + wt (p.getLastD (0,0)).2 (q.headD (0,0)).1 + links q := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => cases q with
      | nil => contradiction
      | cons b q => simp [links]
    | cons b p =>
      have he : (a :: b :: p).getLastD (0,0) = (b :: p).getLastD (0,0) := by
        simp only [List.getLastD_cons]
      simp only [List.cons_append, links, he]
      rw [← List.cons_append, ih (by simp)]
      abel

theorem rearr_cost (a b c d : P) (n : ℕ) (ha : a ≠ []) (hb : b ≠ [])
    (hc : c ≠ []) (hd : d ≠ []) :
    links (rearr a b c d n)
      + wt (a.getLastD (0,0)).2 (b.headD (0,0)).1
      + wt (b.getLastD (0,0)).2 (c.headD (0,0)).1
      + wt (c.getLastD (0,0)).2 (d.headD (0,0)).1 =
    links (a++(b++(c++d)))
      + wt (a.getLastD (0,0)).2 n
      + wt n (c.headD (0,0)).1
      + wt (c.getLastD (0,0)).2 (b.headD (0,0)).1
      + wt (b.getLastD (0,0)).2 (d.headD (0,0)).1 := by
  change links (a ++ ([(n,n)] ++ (c ++ (b ++ d)))) + _ + _ + _ = _
  rw [links_append ha (by simp), links_append (by simp) (by simp [hc]),
      links_append hc (by simp [hb]), links_append hb hd,
      links_append ha (by simp [hb]), links_append hb (by simp [hc]), links_append hc hd]
  cases b <;> cases c <;> first | contradiction | simp only [List.cons_append, List.headD_cons,
      List.getLastD_cons, List.getLastD_nil, links, List.nil_append]; abel

end Sun.Low

namespace Sun.Low

def edgeTest (D old new a b c d e f x : ℕ) : Bool :=
  valid D a b && valid D c d && valid D e f &&
  valid D a x && valid D x d && valid D e b && valid D c f &&
  (new + tariff D a x + tariff D x d + tariff D e b + tariff D c f ==
    old + tariff D a b + tariff D c d + tariff D e f + D)

theorem edgeTest_spec {D old new a b c d e f x : ℕ} (hD : D ≠ 0)
    (h : edgeTest D old new a b c d e f x = true) :
    (new:ℚ) + D * (wt a x + wt x d + wt e b + wt c f) =
       old + D * (wt a b + wt c d + wt e f) := by
  simp only [edgeTest, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,he⟩ := h
  have hq := congrArg (fun y : ℕ => (y:ℚ)) he
  simp only [Nat.cast_add, tariff_spec hD h1, tariff_spec hD h2, tariff_spec hD h3,
    tariff_spec hD h4, tariff_spec hD h5, tariff_spec hD h6, tariff_spec hD h7] at hq
  linarith only [hq]

def checkCut (D old new z i j k x : ℕ) : Bool :=
  let (a,b,c,d) := pieces z i j k
  edgeTest D old new (last i a) (first b) (last (j-i) b) (first c)
      (last (k-j) c) (first d) x

def paid (D v : ℕ) (base : ℚ) (p : P) := (D:ℚ) * (links p + base) + v = 0

theorem checkCut_spec {D old new x : ℕ} {base : ℚ} (hD : D ≠ 0)
    (a b c d : P) (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) (hd : d ≠ [])
    (hs : smallFields (a++(b++(c++d)))) (hp : paid D old base (a++(b++(c++d))))
    (h : checkCut D old new (packed (a++(b++(c++d)))) a.length (a.length+b.length)
      (a.length+b.length+c.length) x = true) : paid D new base (rearr a b c d x) := by
  have sa := restrict_left hs
  have sb := restrict_left (restrict_right hs)
  have sc := restrict_left (restrict_right (restrict_right hs))
  have sd := restrict_right (restrict_right (restrict_right hs))
  simp only [checkCut, pieces_spec _ _ _ _ hs, Nat.add_sub_cancel_left,
    last_spec sa ha, last_spec sb hb, last_spec sc hc,
    first_spec sb hb, first_spec sc hc, first_spec sd hd] at h
  have he := edgeTest_spec hD h
  have hq := congrArg (fun y => (D:ℚ)*y) (rearr_cost a b c d x ha hb hc hd)
  unfold paid at *
  linarith only [he,hq,hp]

theorem split3 (p : P) (i j k : ℕ) (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hk : k < p.length) :
    ∃ a b c d : P, p = a++(b++(c++d)) ∧ a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
      i = a.length ∧ j = a.length+b.length ∧ k = a.length+b.length+c.length := by
  let a := p.take i
  let t := p.drop i
  let b := t.take (j-i)
  let u := t.drop (j-i)
  let c := u.take (k-j)
  let d := u.drop (k-j)
  have ha : a.length = i := by simp [a]; omega
  have hb : b.length = j-i := by simp [b,t]; omega
  have hc : c.length = k-j := by simp [c,u,t]; omega
  have hd : d.length = p.length-k := by simp [d,u,t]; omega
  refine ⟨a,b,c,d,?_,List.ne_nil_of_length_pos (by omega),List.ne_nil_of_length_pos (by omega),
      List.ne_nil_of_length_pos (by omega),List.ne_nil_of_length_pos (by omega),by omega,by omega,by omega⟩
  simp only [a,b,c,d,t,u,List.take_append_drop]

def legal (m i j k : ℕ) : Bool := decide (0 < i ∧ i < j ∧ j < k ∧ k < m)

theorem change_spec {D old new x z i j k : ℕ} {base : ℚ} {p : P}
    (hD : D ≠ 0) (hx : x < W)
    (he : z = packed p) (hs : smallFields p) (hp : paid D old base p)
    (hL : legal p.length i j k = true) (h : checkCut D old new z i j k x = true) :
    ∃ q : P, q.Perm ((x,x)::p) ∧ changeCode z x i j k = packed q ∧
      smallFields q ∧ paid D new base q := by
  simp only [legal, decide_eq_true_eq] at hL
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd,rfl,rfl,rfl⟩ :=
    split3 p i j k hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
  subst z
  have hperm := rearr_perm a b c d x
  refine ⟨_,hperm,changeCode_spec _ _ _ _ _ hs,?_,
    checkCut_spec hD _ _ _ _ ha hb hc hd hs hp h⟩
  intro y hy
  rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with hxy|h'
  · rw [hxy]; exact ⟨hx,hx⟩
  · exact hs y h'

end Sun.Low
namespace Sun.Low

def nextFee (D old z i j k x : ℕ) : ℕ :=
  let (a,b,c,d) := pieces z i j k
  let u := last i a
  let v := first b
  let s := last (j-i) b
  let t := first c
  let r := last (k-j) c
  let q := first d
  old + tariff D u v + tariff D s t + tariff D r q + D -
    (tariff D u x + tariff D x t + tariff D r v + tariff D s q)

def run (D lo hi : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | v::vs, n, m, z, old =>
    let i := v % 4096
    let j := v / 4096 % 4096
    let h := v / 16777216 % 4096
    let new := nextFee D old z i j h (n+1)
    (lo ≤ new ∧ new ≤ hi : Bool) && legal m i j h &&
      checkCut D old new z i j h (n+1) &&
      run D lo hi vs (n+1) (m+1) (changeCode z (n+1) i j h) new

end Sun.Low
namespace Sun.Low

def labels (s : Switch) : List ℕ := [s.a, s.b, s.c, s.d]
def ports (ss : List Switch) : P := ss.map fun s => (s.a,s.d)
def singles (xs : List ℕ) : P := xs.map fun x => (x,x)
def baseSum (ss : List Switch) := (ss.map Switch.val).sum
def ws (ss : List Switch) := ss.map Switch.w

def bill (D a b c d : ℕ) :=
  tariff D a b + tariff D b c + tariff D c d

def blockTest (D : ℕ) (s : Switch) : Bool :=
  valid D s.a s.b && valid D s.b s.c && valid D s.c s.d &&
  valid D s.a s.c && valid D s.c s.b && valid D s.b s.d &&
  (bill D s.a s.c s.b s.d == bill D s.a s.b s.c s.d + s.w)

theorem block_spec {D : ℕ} (hD : D ≠ 0) {s : Switch}
    (h : blockTest D s = true) :
    Switch.valid D s ∧ (bill D s.a s.b s.c s.d : ℚ) = 3*D + D * s.val := by
  simp only [blockTest, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,he⟩ := h
  have hq := congrArg (fun y : ℕ => (y:ℚ)) he
  simp only [bill, Nat.cast_add, tariff_spec hD h1, tariff_spec hD h2, tariff_spec hD h3,
    tariff_spec hD h4, tariff_spec hD h5, tariff_spec hD h6] at hq
  constructor
  · unfold Switch.valid Switch.val
    have h0 : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    field_simp
    linarith only [hq]
  · simp only [bill, Nat.cast_add, tariff_spec hD h1, tariff_spec hD h2, tariff_spec hD h3,
      Switch.val]; ring

def fixedBill (D : ℕ) (ss : List Switch) := (ss.map fun s => bill D s.a s.b s.c s.d).sum

theorem fixedBill_spec {D : ℕ} (hD : D ≠ 0) (ss : List Switch)
    (hs : ∀ s ∈ ss, blockTest D s = true) :
    (fixedBill D ss : ℚ) = 3 * ss.length * D + D * baseSum ss := by
  induction ss with
  | nil => simp [fixedBill, baseSum]
  | cons s ss ih =>
    specialize ih (fun r hr => hs r (by simp [hr]))
    change ((bill D s.a s.b s.c s.d + fixedBill D ss : ℕ) : ℚ) =
      3 * ((s::ss).length : ℚ) * D + D * (s.val + baseSum ss)
    rw [Nat.cast_add, ih, (block_spec hD (hs s (by simp))).2, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

def smooth (D : ℕ) : P → Bool
  | a :: b :: tail => valid D a.2 b.1 && smooth D (b :: tail)
  | _ => true

def linkBill (D : ℕ) : P → ℕ
  | a :: b :: tail => tariff D a.2 b.1 + linkBill D (b :: tail)
  | _ => D

theorem linkBill_spec {D : ℕ} (hD : D ≠ 0) (p : P) (hp : p ≠ [])
    (h : smooth D p = true) :
    (linkBill D p : ℚ) = (p.length : ℚ) * D + D * links p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simp [linkBill, links]
    | cons b p =>
      simp only [smooth, Bool.and_eq_true] at h
      rw [linkBill, Nat.cast_add, tariff_spec hD h.1, ih (by simp) h.2, links]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

def startTest (D v : ℕ) (ss : List Switch) (p : P) : Bool :=
  ss.all (blockTest D) && (0 < p.length : Bool) && smooth D p &&
  (linkBill D p + fixedBill D ss + v == (p.length + 3*ss.length)*D)

theorem start_spec {D v : ℕ} {ss : List Switch} {p : P} (hD : D ≠ 0)
    (h : startTest D v ss p = true) :
    (∀ s ∈ ss, Switch.valid D s) ∧ paid D v (baseSum ss) p := by
  simp only [startTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,he⟩ := h
  have hq := congrArg (fun y : ℕ => (y:ℚ)) he
  simp only [Nat.cast_add, linkBill_spec hD p (List.ne_nil_of_length_pos h2) h3,
    fixedBill_spec hD ss h1, Nat.cast_mul, Nat.cast_ofNat] at hq
  refine ⟨fun s hs => (block_spec hD (h1 s hs)).1,?_⟩
  unfold paid
  linarith only [hq]

theorem singles_cost (xs : List ℕ) : links (singles xs) = cost xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      change wt a b + links (singles (b::xs)) = wt a b + cost (b::xs)
      rw [ih]

theorem flat_singles (ss : List Switch) :
    singles (ss.flatMap labels) = ss.flatMap Switch.diag := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change singles (labels s ++ ss.flatMap labels) = Switch.diag s ++ ss.flatMap Switch.diag
    rw [← ih]
    simp [singles, labels, Switch.diag]

def spine (ss : List Switch) (n : ℕ) (p : P) : Prop :=
  ∃ V : List ℕ, p.Perm (ports ss ++ singles V) ∧
     (ss.flatMap labels ++ V).Perm (List.range' 1 n)

theorem spine_step {ss : List Switch} {p q : P} {n : ℕ}
    (h : spine ss n p) (hp : q.Perm ((n+1,n+1)::p)) : spine ss (n+1) q := by
  obtain ⟨V,hp0,hp1⟩ := h
  refine ⟨V ++ [n+1], ?_, ?_⟩
  · have he : singles (V ++ [n+1]) = singles V ++ [(n+1,n+1)] := by simp [singles]
    rw [he, ← List.append_assoc]
    exact hp.trans ((List.perm_append_comm (l₁:=[(n+1,n+1)]) (l₂:=p)).trans
       (hp0.append_right _))
  · rw [← List.append_assoc, List.range'_concat, one_mul, Nat.add_comm 1 n]
    exact hp1.append_right _

theorem good_from_spine {ss : List Switch} {p : P} {n D mask : ℕ}
    (hD : D ≠ 0) (hs : ∀ s ∈ ss, Switch.valid D s)
    (hv : spine ss n p) (h : paid D (sweight (ws ss) mask) (baseSum ss) p) : Good n := by
  obtain ⟨V,hp0,hp1⟩ := hv
  have hz : links p + baseSum ss + (sweight (ws ss) mask : ℚ) / D = 0 := by
    have h0 : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    unfold paid at h
    field_simp; linarith only [h]
  obtain ⟨l,hl,hz'⟩ := applySwitch D (singles V) ss mask hs p hp0 hz
  have he : singles (ss.flatMap labels ++ V) = ss.flatMap Switch.diag ++ singles V := by
    rw [← flat_singles]; simp [singles]
  change l.Perm (ss.flatMap Switch.diag ++ singles V) at hl
  rw [← he] at hl
  have hp : l.Perm (singles (List.range' 1 n)) := hl.trans (hp1.map _)
  obtain ⟨q, rfl, hq⟩ := (congrFun (congrFun
    (List.eq_map_comp_perm (fun x : ℕ => (x,x))).symm l) (List.range' 1 n)).mp hp
  exact ⟨q, hq, (singles_cost q).symm.trans hz'⟩

end Sun.Low
namespace Sun.Low

theorem run_spec {D low high fee : ℕ} {ss : List Switch} {p : P} {n i : ℕ} {vs : List ℕ}
    (hD : D ≠ 0) (hs : ∀ s ∈ ss, Switch.valid D s)
    (hw : Subset.Covers (ws ss) low high) (hm : low ≤ fee ∧ fee ≤ high)
    (hf : smallFields p) (hv : spine ss n p)
    (hp : paid D fee (baseSum ss) p)
    (ht : n + vs.length < W)
    (hr : run D low high vs n p.length (packed p)
      fee = true)
    (hi : n ≤ i) (hi' : i ≤ n + vs.length) : Good i := by
  induction vs generalizing n p fee with
  | nil =>
    obtain ⟨mask,rfl⟩ := hw fee hm.1 hm.2
    have hni : i = n := by simp at hi'; omega
    rw [hni]
    exact good_from_spine hD hs hv hp
  | cons v vs ih =>
    by_cases hni : i = n
    · obtain ⟨mask,rfl⟩ := hw fee hm.1 hm.2
      rw [hni]
      exact good_from_spine hD hs hv hp
    simp only [List.length_cons] at hi' ht
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hm',hL⟩,hc⟩,hr⟩ := hr
    obtain ⟨q,hq,he,hf',hp'⟩ :=
      change_spec hD (by omega : n+1 < W) rfl hf hp hL hc
    have hlen : q.length = p.length+1 := hq.length_eq
    rw [he, ← hlen] at hr
    exact ih hm' hf' (spine_step hv hq) hp' (by omega) hr (by omega) (by omega)

def beginTest (n D v : ℕ) (q : Subset.Layers) (ss : List Switch) (V : List ℕ) (p : P) (vs : List ℕ) :
    Bool :=
  let X := ss.flatMap labels ++ V
  let Y := ports ss ++ singles V
  (D != 0) && (ws ss == q.weights) && q.check &&
  (q.lo ≤ v ∧ v ≤ q.hi : Bool) && (n + vs.length < W : Bool) &&
  (X.length == n) && ((bitset X ||| 1) == 2^(n+1)-1) &&
  (Y.length == p.length) && p.isSubperm Y &&
  p.all (fun x => decide (x.1 < W ∧ x.2 < W)) &&
  startTest D v ss p && run D q.lo q.hi vs n p.length (packed p) v

theorem begin_spec (n D v : ℕ) (q : Subset.Layers) (ss : List Switch) (V : List ℕ) (p : P) (vs : List ℕ)
    (h : beginTest n D v q ss V p vs = true)
    (i : ℕ) (hi : n ≤ i) (hi' : i ≤ n + vs.length) : Good i := by
  simp only [beginTest, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,
    List.isSubperm_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD,hq⟩,hw⟩,hm⟩,ht⟩,h1⟩,h2⟩,h3⟩,h4⟩,hf⟩,h5⟩,hr⟩ := h
  obtain ⟨hs,hp⟩ := start_spec hD h5
  have hv : spine ss n p :=
    ⟨V, h4.perm_of_length_le h3.le, bitset_perm _ _ h1 h2⟩
  have hc : Subset.Covers (ws ss) q.lo q.hi := by rw [hq]; exact q.spec hw
  exact run_spec hD hs hc hm hf hv hp ht hr hi hi'

end Sun.Low

namespace Sun.Low
def smallData : List ℕ := [
0x0806010307020504,
0x080609030104050207,
0x0a080402030705010906,
0x0b0705090604030102080a,
0x0c08040a020601090703050b,
0x0d01050906080a0b040307020c,
0x0e04050703020c0906080a0b010d,
0x0f0d0502080c09060103070b0a040e,
0x100e06080c090305040a02070b010d0f,
0x110d0f010b030709050406020c080a0e10,
0x120c0806010502100e040a0b0d0f09030711,
0x13090f0d0705020c100e040601080a0b110312,
0x14100e040a0b0705010608020c1203110d0f0913,
0x15130106040e10020c12110d0f090305070b0a0814,
0x1614100e04060103020c121107080a0b090f0d051315,
0x17070106040b03051315090f0d11120c0814100e0a0216,
0x18120c02070b0a080d0f0915131103050106040e10141617,
0x1911171315090f0d1614080a0b070106040e100c0205031218,
0x1a100c0814160e060418120a020517070d0f01131509030b1119,
0x1b0f0d0801060e0a0b1119171614100418120c020503070915131a,
0x1c080701060e0a020c0915131a10141612180405030b1911170d0f1b,
0x1d0b1315090c1218040305171911070d1b0f01060e1a101416020a081c,
0x1e0c02070106031218151305090f1b0d171614081c1a100e040a0b11191d,
0x1f191d1b0d07010b131a1c080a11120302040e101416170509150f06180c1e,
0x201c0814161707031b0f0d05020418100c121e1a0a0e060111190b1509131d1f,
0x211e0c1218150f0905171614100e0d1b1d1f1911070b0a040608020301131a1c20,
0x221a1e120a0e16141018201c0807191713011d1f110f1b150b0d05030406020c0921,
0x231305070309210f1b151804021a1c201f191711120a0e061e0c10141608010b0d1d22,
0x24060e16201c1a1e0c1218150f030d010802070905040a0b11191f17211b1d2214101323,
0x25231317111f201c0801050210040a0e1a1e21090c1218151b0f0d1614221d190b07030624,
0x26160e2224060f150b0d1707050111191f04141c1a02101820080a120c1e21030913231d1b25,
0x271f17252313151b0d11191d2224180c120a0e1602070b05010f032109061e1a1c081410042026,
0x281014160801050307020a11191d1b15132325171f0b040e0d0f090c182406221a1c2026121e2127,
0x291d010719172523130d0b05090c031527211b0f111f0418100e1614080a0226121e0624221a1c2028,
0x2a1e0c211b0f09060a1a1c08141028201f27150302040507172523130d0e16262224181211190b011d29,
0x2b1b1518242214102820260a02081c1a0e160d0f0601041f191d2927030b0705132325111709211e0c122a,
0x2c281014081c1a1e2a262004020c1824220e0d1606120a0b191d1f29272117050701090f151b03111323252b,
0x2d27211709132325110701292b1b0d050b191d1f040e0a02121e2a2616060f15030c18242214081c2028101a2c,
0x2e2c28201c08021014222418040b150f1b1d2b290d03210c1e2a2612161a0a0e06011f191705132325110709272d,
0x2f2b1d1b0f032d27290d080216142224062a1e0c2109150b1917252313050711011f040a261218100e1a1c20282c2e,
0x302a1e1a1c200410282c2e0a2612160e020c1824062214080d0f0915272d031b21170705011d191f292b0b111323252f,
0x31292b2f252313111202050d1b1d191f272d030b040a081c1a2e220e1614102c2820262a1e0c18150f2117090701062430,
0x321614222e2c1a1c2028100e04180624302a1e0c122602080a110b2b1d19172f25231309211b150f01050d07032d27291f31,
0x33150f09272d030504183024060e1a1c20282c2e221408100c020a0b19112523130107170d291f312f2b1d1b211e122a261632,
0x34262e1a1c20282c10040b2b1d19172f31290d08142232160e0624302a1e120a0205032d27180c21252313111f0107090f1b1533,
0x352b0b03211b25231305021e2a120e160d0830240c18272d3315090f0601040a1117072f31291d191f2028102c1a1c1422322e2634,
0x36060a020e04181014081c1a2e2c2820342616322224302a120c1e21331323252b2f31290d1b0f15032d271f011d19170509070b1135,
0x3735342616322214100c0305040601070d1d29312f2b0b1f191113232517090f1b211e1a1c0820282c2e0a0e02122a30241815272d3336,
0x3810282c2e2634201c08141632221a1e360602041f1d29312f17190701050309210c122a30241815272d331323252b0b0a0e0d1b0f113537,
0x3927261c102c2820040e1a16120f031b21171f2325332d2b352e0a06181402053132222408132f34191d07110d2937010b09150c302a1e3638,
0x3a32161422243018201f312f2b0d07081c1a0e0a120c060204010b1917210f1503112523130509272d33361e2a262e2c281038343537291d1b39,
0x3b1f312f252313153321390f1b2b1d1911353729272d030d0e04180c302422321614103834262a06121e361a1c0820282c2e0a0b0109071705023a,
0x3c180c211b15332d030f090b132325050717191d2b2f312927393735343810282c2e1a1e363a32221614081c2004010624302a12260a020e0d111f3b,
0x3d1d19171f3b31293735343810282c2e221416323a361e1a1c20040e0a262a30240609032d272133151b390f010b2b2f07020c080d052523131112183c,
0x3e3a321620282c240c3c18302a1206081c14103834353b0507191d23252b1b0d29311f0b092133361e020e221a2e260a040137390f15272d03112f17133d,
0x3f21271812032d33090f391b2b0d072f3d3b311f293735252313150b1d1917110a2e2c2820040e1038343c0c1c08010502061a1e362a30241416323a26223e,
0x40383420282c2e263a36060205130b1917070d2b1d23252f3d3b35370129311f110a041008302a121e1a0e163e322224141c0c3c1815332d031b0f392709213f,
0x412f313b353701292b2523131d3d332d271f17111907050b15030d0820281038343c1824302a361a220e020a262e2c04141c0c06090f1b393f211e1216323a3e40,
0x423c1824060f032d27151b1d2937010b0933363a16201c1a1e2a30393f210c1211072f2b353438403e322226020e040a2e2c281014080d0513232517191f313b3d41,
0x43350b0d03213f39370107191f3b31292b25231305023a36332d2709151b0f11172f413d1d22260a0608403e322e0e1216201c1a2c281038343c0c04142418302a1e42,
0x4428100e02262e3e1614081c1a2c40383420040b05071917110a122a3024183c42363a3222060c1e213f3937291f313b3d412f2b1d0d010f031b15272d33091323253543,
0x451b0309213f390f150b051323252b2f413d1d0d1614100c080a040e0624302a1e12423c18201c1a02071711191f013735433b3129272d33363a323e2e22263438402c2844,
0x46260a1a2c24141c2018150f013735433b312f413d13231d1b0d0e121e423c34442810384008041f190702222e323e163a362a06090c30393f2127292b250517110b032d3345,
0x4737290d01041014243008403834351107090517252b1b45332d27213f390f1513231d222e1a1c2c44282018120e020c3c421e2a360603433b3d412f311f190b0a163e323a2646,
0x48443a02072f2b25052337414632222927150b031b45393f211e0f1914081c2028101a01311f1d0d1117090c120a262a302406362e3e160e0418423c2d33133d3b433534382c4047,
0x49251a13100b0e1622382c2e361e21030d431135393f45150c0a142305193426201c1b17020701293b313d2733302a120f091f0428463237471d2b2f412d3c42182406083a3e404448,
0x4a46262a30484428201c14242c040b112f413d3b311f213f3937292b35343c42120e16083e4038100c1e360622322e0a1a3a0207010f09332d2718151323250517191d0d43031b454749,
0x4b2d23374729272440382c133d410528100c081432460a2e3e26161a1c201206010b1149430d252f2b353b31333642183c1e0f393f212a3a444830340207030915451b1d19171f040e224a,
0x4c011536424a34301b273d4137393f45473132463e3a1e28140f120725351f0d17210918041a333b49432b2f032d3c480c08161c262e2a02102c382220444024060e0a190b1d29131105234b,
0x4d0d081c201614223e322e0e0a023a362a0624183c0c4830393f21171f3b43493537474038344428102c1a1e424a4626121107030913231d3d412f31292b25050b19272d334b451b150f01044c,
0x4e3e3a322e0e221408070d161202050901132325110a26464a421e361a1c2c4448302a0618244c403810282004343c0c030f213f39454b332d271f1d3d412f17190b151b2b29313b35374749434d,
0x4f413d1d013729474038343c181028201c0830480c2414044c442c1a0a0e2e3e161719072f2b0d4d4349353b311f272d334b451b393f21030f09150b1125231305020622323a26464a421e362a124e,
0x503c424a4c40382c2e223246414b45473723250d133d3b310109150b0e022634352f2b1b302a4e480c081c1a10141907032d3336060f05281e0a0420443a3e1612182427393f2111434d49171f291d4f,
0x511f112505232d3c1e32464a4c403e4e480c020a12030f0917494d433b29312f213f392b070147373534262a06184236332715130d0e1a2c3810081c20042e2224301b454b414f3d1d0b1914163a442850,
0x523a362e423c5028323e262523192d031149474f1d3d2f2b1b45152724302a4e48442034353b0b13334b41464a4c402c38100e02070d434d17213f3937011a1c16080c1e0a0418120622140f050929311f51,
0x534d49433b3d1d4f47010f2d33312f3503072b290d25171b30393f211e060e1018122034382c1a0a464a4c40242214081c16263e4e2a3a32372319110b09152751454b4105131f042e36423c502844480c0252,
0x54421827243034382c2e22100c02070d2b1d1b15334b1e06363a521a1c160e0a323e26122028503c2d23370f1408041f293b31011305190b3d41464a4c40474f5145393f212a4e484443352f2511030917494d53,
0x5532462825352e263e3a1e24300f0137232d033f2f4105313d4f1d07494d432b204402344a4c38220a121a130b0e102c401419503c48521c1b534729275145333b041f170d164e061815094b392a2111080c364254,
0x562e1a2c2844483c4206012b0b1038201814404c4e0c363a1e24081c52534d43413d2f3f451b051719032d15333054514f4b392731323e464a5034262a0212160e220a1107043b4925210f1d1f090d13233537472955,
0x57031b1c1a28444038204c4e423c48523e464a2634500804102c2e2a12060f110b07090d394b331d293701152d27474925053d4f4117213f4555534d432b353b5154300c0a0e163a361e242232312f1913231f18140256,
0x5834504a463e3a52564f4b39213f030c1206081c1b0f33130e1614182445552901072f3132221a1e2a26272d1517412b251d191f23353747534d4349515430483c422e4044020d0b09053d3b040a11102c28204c38364e57,
0x594f2f2b41170708140216201f3b1d3d1026521c1135252313094b332d030c1806241e2a393f2127151b0504282c2e404c38363a4a463e49575154304e423c4844561a0e223231470137294555534d430d0f120a0b19345058,
0x5a323a44434d491127241e3c484e0c0a2e2a02040622263458573f4547311f0b05555019144056521c102c1a25284641373523132f031218424a0e293b1d533d4f4b090d392b2d151b210f3054513336384c2017163e08070159,
0x5b2901071d1536334555535256443a0209212f3f572d434d4947374117050f30122a2e182440141006221a04202b1b030c0a0e132c383458263e16081c484e4c4a4254513b311f351125230d394b4f593d270b19503c1e2846325a,
0x5c5850083420282c40384c4e2224453f211e2a5a5644020507041a0e3a32161418151b111c52481026120a2e3e464a423c2731473735231f3b25333606032d434d5355292b0b192f41175957495154300c09010f1d3d4f4b390d135b,
0x5d5226200c481c163e252f35231f2e2c28464137190b135b593d10221a18060f094b392b2d3c505553430d02564f47013105325a4e2a21031b1d0708140a041211174d493b29275154424a0e24453f575834384c40443a1e361533305c,
0x5e52483c4236384c402c28443a564f413d1333275703190b1d1a2e222026320618120f210c152d2b534d43492511170507040a0e1e2a5a4e3e464a5034585c3054513b312f3f452408101c1b39353729555b5947011f230d161402094b5d,
0x5f4907190b0a0129555b131a02141612060f1d22322652534d432d334b5d574e363a1e0c101c204c3840473d313b2505091824083450585c3e464a423c4844282c2e565a2a3054514f59412b1b030d17112715453f2f21393735231f040e5e,
0x605442122a3a44484e5a1e0c30085c583438404c4a1a2c28503c2d23131f312f0709035d4b0f21250d161c20263e5256595b3b3d4f4729011119171b1d0b1014220624181545512733362e5e0e0205040a463255534d4349573f392b3537415f,
0x615c58504a463e2e2c1a1c102820384c4008141632060c172b2d151812260a043b5f5e0e02094f4b45391b534d433537014729555b130b19343a445652483c27215d331d3d31051125231f0d07495759412f3f030f515430242236424e5a2a1e60,
0x620a50555b132c1a224c3834083e494d432b531b5d521c1617151d0b3b35230d09182e40241e4b4f1f2901061005040e3a02072f414628145a3237393f45030f192d3c484e366054424a5e5f515759564420122a300c212731333d47112526585c61,
0x63453f212f3438361e240803131907040e5e322214020601595b55534d43414f3d31050d231f1d2528443a1617204c4e57271b5d4b332d15090c30486054510f3937294711352b615c58504a463e495f3b0b102c40183c42121a1c52565a2a262e0a62,
0x6450283a44486054383402044c4008145c5820161c62464121393f4d5b594f51454729224a421e5a322e3e2625131f1d3d3b354353612b1b304e061a52565e5f554b5d57491927242c362a15032d3c0c18100e120a0509332f170d0b07110f3723310163,
0x65634515333b5f5e4a4c4e625226204335371934585055531d040e3a56402c3822295b593d474f515460362e1f0d1b062724305c612b2f3f210f394b5d572d3c4218100b0531322844481c11120c03081602145a2a1e0a010907494d172523131a3e464164,
0x6662523a2a4e5a32460a0212263e2e425460361e3c2d2337471d221a2c286450585c612b070d29312f352511195f410555534d494344480c030f09060104182427573f213363454b5d39303438404c4a5e56595b3b3d4f511f171b15131014081c20160e0b65,
0x67615311100b1d0f4b5a14404c4a0e061e211b1c08164e0c03091804122044483c4254305c3e46323a525d3363651f0d172b295b593d050701474f5602265e5f5157583419412f3f392a2e2c1a282513232d0a626450553735494d433b31271545242238366066,
0x685e564f615c5826521c10221614280407020519234b5a4e57434d493b3d413747535d480c08131a2e4a4c402c383642181220443a34506459171f1d0f1b305460241e66620a2d3c32463e252b0d0e0b0906453f392a211101152731295b555f5133636535032f67,
0x693c505537473d3b434d491135614f1f20224a2e2c13032117672f3f391b2b07253363650b041d0f1545240e065e5f5154601e1a28464164626642360c08140d01595b2931323a0209101c4844405652535d4b5a4e163e5c302a18120a1905232d5727265834384c68,
0x6a68043b5f6725231f0d61531d13590137555b292440565e060921032f3a4402074951573f45392a301b2731474f3d412b2d15180c080e0a626428054b0f141026585c3e46323c425460363363650b1911174d433534504a2e2c384c22201c1612664e5a1e1a52485d69,
0x6b5d393f57031b21090b3d33151311072b615c58201c1614190a020e561a1e4b690f060c484e5a32464137230517672f25353b5b594f472931011d0d43494d53555f5e2e2c40684c4a656345511f04083e3a36605442183024272d3c506428445262662a1226343810226a,
0x6c6662523e080a464a65634515183c50642805231325262a3034382c10040137415f191d1f514f2f2b071112425460480c09215d393f574947404c686a5e560e023a4420585c6167171b0d032d0f694b1e362e1a1c1614222931333d595b3b0b2724064e5a3255534d43356b,
0x6d5b59560e040a262e3e32464a4c684038102c286450585c61676b3534201c1606121e5a4e2a302427393f575d4b690f0d2b070b0915180c48443a366054423c2d191408111f17252337555f5e6a22293b656345514f47494d43531d1b212f3133133d41050203011a5262666c,
0x6e465a1e0c15174341595644285f515460483c424e6266123e222e5e060f190308302a6c5c61352325130b65635d393732160a205850343a36384c642c043b1d2b012947531b1c1440686a4a0e025226101a1824455b556b67494d0d053d271f4f4b69573f2f2109071131332d6d,
0x6f6345472924060f515f49676b6d01373523251d070531323a4a5e5644282c1a22140d615c585034192f3f394b4f3d41170c032d575964620a0e101c111f0b653b0420384c686a463e4e5a2a2e4008305460666c18121e215d692709135b55534d432b1b153336423c48522616026e,
0x706c2a215d57393f2f35234b5a14323747404c22382c1011494d430d1d0b135b6b67251759412d191f3b31292b070315016d65615c5826021a52531b0f693c4254515f554563333d0528466e6a685e4a2e18040a6264503420443a1e6660360c094f560e081c484e163e30120624276f,
0x71555b13094b4f413d050d615c5850343a4a463e12060a11013735231f0b150c212f19033f45636f0f3927695d483c422e2c28256b6d653b1d3330546024293132160e080420384c6840474951572d2b1b1c26221410186c662a1e361a6a6e0207675f5e52534d43175964624e5a564470,
0x726024295b55052844706c6662646e46412f2b2d4b233543575d69270642545133151d3b0b09101422384c4a5e6a6804070f12181f132c2e364e2a301b53523a1e5a3237474f3d3101110d0c0321174d495f67256b6d5956403e1a0e0816020a19503c481c202634585c6165636f45393f71,
0x7365615c58503426320608141827695d031211192937350d1b05070b2b1d13232549572d434d53555b45636f71676b6d596462525e4a463e1a1c2038220a0e040147313b5f514f4b393f210f333d2f411716026e6a68706c661e36423c481028443a565a2a4e4c402c2e1f09150c3024605472,
0x7468323a16140806120a26026e6a463e5c58201c5262645941171903151b1d1a1e242236424e5a565e0e0d2b2d57514925233537473d3372605430480c1011311f2e4a5034384c402c2844706c662a39213f45636f0f016d6561716b5b5529132f4f094b5d69273c18040b0507675f3b434d5373,
0x7572423c48521c260a122a026e6a464a5034191f23132955716165353701474957390f060408030d0509071131321620585c3e401422241e36384c685e0e3a44706c66605430180c100b152d2b25282c2e1a565a4e6264595b6b2f3f2117675f3b5127695d1b1d3d534d43414f4b3345636f6d7374,
0x763a3e32314737393f212f4f412b010b04281a220605071913290e5e521c11171f2335656d737468401416080c0a2634204c38102c2e026e6a464a50585c61716f63454b090d1b150f12183c42361e2a666c7044565a4e62645957032d333d1d2549434d53555b6b675f3b5127695d48602430547275,
0x77695727514f593d0b1143493534382c4068704d5b2319735f1f29474c161a131702120c060e071c2018100921412f61710d08145c6c585064283a44526b67050a326e72563633456f243048605415310163653b6d74042e5e4a226a5a1e423c2d031b252b1d5355370f4b755d393f2a264662664e3e76,
0x785a4b690f515f73746860241e36424e62645034382c2825130d2319373565634555534d4957433b5b6d594731292f3a322611016f725430392b615c6a221d1f2e04123e76716b6775213f0327180608404c4a666c2a026e46412d3c480c0a14161c1a525d333d05100e5e5644705820171b150b07094f77,
0x79596462767155534d4344706c666054510f391b1d2523352e4a50342f213f03071719135b6b6d01152d2b61774f413d334b09050d142232313b0b111f657374684c38363a1e1a040e026e6a463e495f677572424e575d69273c18402c28305c58201c102616080c48525e565a2a120a062429374745636f78,
0x7a434d53555b6b712f3f2117191135372901060905257567070f1d1f230d14403e464a5e5f51494731323a52260a0b2b413d3b656d7374684c22161a2e2c2844706c667662645913101c1b3945636f783048605472423c27695d4b333638203450585c6a6e020e1e24080c12180403152d574e2a5a564f617779,
0x7b6c7058345008767161676b75211e60725451572729313d412d335d393f030b054b5a2a66120c201f654f7779595b6d3b040e0a191d224e786f634524404c38101101072f252b0d13091536424a3a3e4632687473693c180602562e1a2c2814233543445262646e6a5c53555f5e261c48301b0f3747494d17167a,
0x7c100b01150f113129555b1303572d2b614f1f19071725053d7374684c38402c1a026e6a463e494737393f45636f784e5a2a12043b35230d090c18240632161408207a62645941434d531d1b1c52562e5e5f51547260483c424a22363a1e0e0a263450585c302844706c6676712f6b6d6577796775332127695d4b7b,
0x7d1d0d231317415964627a763a521c1b39210f121119070137352e181f657779675f51546066033f2f4f565e323e464a50585c6a6e020642721e2a5a4e577b6c706874736d434d536171555b6b752505094b3345636f783024224c3834080a042844483c27695d3d3147493b0b152d2b290e1626200c361a2c4014107c,
0x7e060c212a1e3a44481c20042e2c285f3b313d0b6577794f1d532b256b5b6d59645034085c58265e5652763e466e6a68325a140a05737410020712301b1119232d3c786f6333512715132f3f57397b66627a4e16224c3836607c4a0e1a725442186c7071610d034555374740242901174d43414b091f354967755d690f7d,
0x7f7d1d0f515472363a521c1b05172b414f4b332d5727695d21090b040e1e2a2e356b5b5571767a6264597977656d010816224e5a5644706c7b75675f3b311f19110a2632684c2038402c28250749434d53615c5850342f2945636f7830483c421266033f3937473d73745e4a463e1a6a6e02140d2313151824607c100c067e,
0x80480c4e5a786f727e062a3a56524428646e6a222034260a32464a7c6024404c38364254305c58706c181f0d2b434d49514f4b395d75211e120f05415f5e74684737557d231402091767617779595b6d011d2945636573693c50080e163e256b767a62667b03573f712f07192d15130b041a1c102c2e35111b2731333b3d537f,
0x816f45637d552d273d41646e627a221f230507675c0870562c1a33212f493501150f09032a6c302b3834502840766b5b6d3b20040a0e3a48527e7254061b0d0b43117f3e4e5a42180c107c4a26746832141325757b39535d6973655e513137174d4f59795f191d472e02364c6a463c12661e6024784b4458573f29776171161c80,
0x822e3e767a0a0b2b413d4f4b7b35111c1a1614107c805c61716b6d737468706c1809213336384c402c280412423c48443a2f070d085058201759646252262a664e5a565e5f515460241e0e13050137477f7d1d534d432d150c026e6a464a34191f23253b657779674957393f031b0f30786f63455b5529313222067e72755d692781,
0x837977615c807c6024080c212f3f031311495154727e061e3638204c6874733d5d6927151b2b0d39353b650b094b4f4117070f332d574e423c4844706c662a5a56521c260a0129374731325e5f67717f7d1d193458504a466a6e0214222e403e763a161a0e0412181f232505102c2830786f6345817b756b6d434d53555b5964627a82,
0x847864414b693c4254603633727e060e04035d533d737d555f3b31320a464a7c802850587044202b434d497f615c6a6e825a562e1a253e1614233537471d076771766b757b6c182a1202080c0d292f193466627a5e68402c384c224e3048523a1e244563650b111c26278151572d0f393f211b156f0105135b59794f771f170910746d83,
0x85835964627a82565a2a2e0a0c18150f090b05171911102c40142220160d617779675f4935231f313d2f07253b0401067e7233756b717666123e464a0e1e2429555b130850585c807c605451575d6927810345636f6d6573745e32686a6e021a36423c48302844706c7b4b4f412b2d434d531d7d7f4737393f211b1c26523a34384c4e7884,
0x86827a7671555b5964620a067e7254513b2549572d334b4f615c3084784e3e402c2844565a2a664a466a6e020e04181416204c38100c085058807c601e3642121a22323a34352e261c52483c27695d756b6d83797765733d1d7d7f4731050719110b03817b6c7068745e5f67170d534d43412f3f210f6f6345242913231f09150137391b2b85,
0x87817b7533514f413d3b3537292b85836d6b5b55534d432d1527695d4b091f230d1416222e423c4844706c667671675f49570345636f7884302a261c1b210f014731325e687473657779596462523a0e04204c4e5a56026e6a464a50585c61393f2f251d7d7f11123e401824080c170705130b193438361e1a2c1028807c6054727e060a7a8286,
0x885064624e4c6832288048443a568286402429712f6725117f7d73745e7a760834382c13090b2b170541597977615c3e26101a16121e662a5a4b4f515758706c7b755d3363651f041d0d07016f458103150f14220a0e026e466a727e061b53473d313b5b6d8385434d495f5537393f2127693c7884300c362e4a7c60544218201c526b35232d1987,
0x89736d6b2521272d0f6f63651f0917072b85837977617f7d234b555b454737392a3a2f3d3b353402067e7254308478646e1e282c38226a5c58500824404c4e5a140d1b1c2616121a36607c8067755d0315331d1301290e0b053111534d4341463e49515f190a7a5e3282862e4a423c6987817b6c666276713f57594f5652480c181074687044200488,
0x8a7e060513292b0712161c20224a7c805c58572d3c425460362e263e76627a828688745e56402c384c68471d19553723140f032133311f0d1153523a1e24453f717f1b1518090b276987817b755d6b5b6d65636f01080e10040a3228645034666c7044480c4e5a7884302a394b4f593d737d5f513b43352f41466e6a721a02174d492567617779838589,
0x8b8886827a627652481c164e5a3231334b232d2b393084783c5064414f3d27240e4a4c68745e2689855361777983595b6b6d3b3565737d7f1b15032f210f090507016f6345553719290d174d43573f71675f28466e6a3e3a080c1014022a2e56725442181a220a1e667b6c704440471d0b1149518187695d7525132c3836607c805c5834201f0412067e8a,
0x8c827a620a08010b3d5983794f0933273c1e87694b0f195f5154607c80676b767129223615135b6d6f63651f77610d1d042844706c7b755d480c1220343a5256728a7e062445810307171126101c160e1a022a393f2f2b855389737d37352e4a50646e46412d57585c6a5e746847313b434d497f1b21253e3084785a32550523141842664e4c382c4086888b,
0x8d636577794f613909102c384c687473698781511f13174d497f7d5f5e7a6276526b6d5b5529471d53432d234b5d756771706c667b35252b2016221440560e04072f4137323a3e6a6e46281a1c110b053d3b3101596f453f575834190327330f211b150c3084783c4844020d085c807c4a50640a2e86888b8385892612067e8a723660544218241e2a4e5a828c,
0x8e807c1038224c686a5c58344a508c825644706c7b8187695d6b75211b0f3961351f1929717f11010a142830847864414f657779672f3d05090b0703151d8b3b31474008026e463e76627a4e060c201c483c2d232517595b55377d7389573f45515f494d53852b430d13836d745e528a7e726f63332726323a361a2c2e182a5a4b1e66425460240e16120488868d,
0x8f7f897374888b55295b6d014745330f392a3a0e1a163e5c807c60817b6c664254511f2e364e06241e87695d526b7608202805323c2d4b237d37191149251d6a466e64627a0a1207675f41597977612b8583132c38343084785a5644404c2286828c504a5e6870585703350d1b534d433b650b15170c0214180410481c2627312f3d4f098d636f713f2175727e8a8e,
0x9088040e4a7c808e7a5e5f412d578911053133252f291987817b8d86561a020d174d493b51547275676b6d74684c38361e282c1013031b1d8b7d37555b597983852b615c308478646e828c50587044486024226a460a2e3e32163a34261c526276666c2a120701084014234b5a4e423c1827067e8a5d390f697353473d0b09156f456365774f1f3543200c213f717f8f,
0x918f49518187693c32555b6b1309212a6c667b657779838589268a7e0616140d2b224e481c523e1211314745638d39353b8b8874687044282c2e565a1e3a3438360c201f170708040b10026e64620a466a1a1d3d4119050f1b031527240e292f3f576f6d594f4b2325755d337254607c808e7a767167617f7d37014c4086828c50585c534d432d735f5e4a421830847890,
0x92864044706c2a02160d230509291d1a1c4810228e62646e466a5c807c4a5e0e0a145a56828c50555f737d374117434d533d5d4b7b03074947278187190b13112658343a080c20180401311f2e36423c690f120645241e6660727e8a526b3565638d392b2d151b217567252f3f576f716177794f595b6d3b33515430847890382c28323e767a4e4c6874888b8385897f8f91,
0x9303151b39574e666252535c3e6a6e023a0e0d05323147291f654f56402e2c389078843054515f2814232d0f69273d0b107c805870685e2622240811122a6c1804888b3b251783131a1c167a828c506459797761713f215d33757b8145638d090c0a1987918f494d4344486036726f0137554b5a1e3c42067e8a8e852b3534204c4a46412f67071d7d7f8973746d5b6b768692,
0x947f8f9187693c7884300f060410110d352f213325281422291d3d313b494d432d41464a3458508c826e64628e7a76666c7044565a4e488a7e72425460817b573f716f01131a1612070b090305020a0c17204c686a927c80888b7d37323e525e0e083a36151b1c268973746d83852b535c6165638d392a1890382c40862e1f27241e19234b5d6b5b594745555f514f7779677593,
0x9579838b555f617153431f0b0a02342016080d0e15694b87916450746d6b757b031b456f8d9385072b2901045e42064e480c09052844807c101a13172f2125352d336068708c827a4a566e727e543877312337393f4d5b65635d67594f1d477d73190f145c4c40242c1c2a1211498f7f76868890183c1e362e323e3a526246413d3b27815157895826226a5a7830846c668a8e9294,
0x965a4e2a8a664236333d413739458d930335110f1e6e468c64740434267a820a503c787d554b2d735f19271890886d6563615c538589586c8494928e5262766a863e08101a131f29170d433b0509213f5751816f717f8f918769234d70381c0c3024547e0e5e2e32161422061220283a020701474f5956726068402c7c8048444c4a497b755d676b251b151d0b2b2f315b7779838b95,
0x97898f7f949531292f61352b434967710d020c207a5e523a34508c8286766b6d5b558b8890788430121622927c4a1a01174d535d573f212513333b3d0b09054b9187816054515f412d237d7374684c3836060e042e18102c402445156f6365777983858e624e3e6a466e6459564f1f1d070f1b398d93757b03111c080a26585c802844706c2a6642727e8a483c6927473719145a321e96,
0x989495797765638d93756780587071767a0a20180c4e6642122a6c7b573f2f174d537374685e4a3a34020e16085c617f473d132c40384c2224067e721a6a6e46415f1911311f293b4925261c107c9286828c503c965a32140f4b0523918f898a8e852b0b041d332d436d8359564f5154604844526264281e362e3e30847890888b7d37010d07030939356b5b55456f151b5d212769878197,
0x999333510f050d16067e8a898f9187694b5a2a6c7b35112567797765737468947f615c08031501070b2b224c382c1a0e135917435727212f3f395d1b458d636f8197190a2d3c4212261c1009183084789088807c924a3a32284456867662669646414f3d1d7d372314402e828c50646e1e24605472756b7170583420041f31958b3b5b6d8385534d494729555f5e6a3e52480c364e7a8e0298,
0x9a927c97777959573f455b6b35030f6f1509390d140216060c8a7e7275335d4b5a561a4a343a361e24183c6987817b6c709894958385898f91237d733d1048444341469612070b131d0137558b3b2517051b7f473132282c402e220e0804685e263e52628e805c58508c827a0a646e6a86767167614f1f51546066424e4c38201c11534d495f192d27292b2f212a3084789088746d65638d9399,
0x9b99938d09101c16141820382c404c4e7a8e8067756b5b6d7468706c7b573f716f636535612f3d59646276866a5c58342622363a44488a7e060e293147534d497f7d732d432b414b5d523e1a13010a111702565a9666605472333084789088508c826e464a5e2e423c32558b8385898f91989495794f515f28253b1d040b193723051b030807122a390d0f150c211e2445818769271f77977c929a,
0x9c90384047117f8f9198706c66031b2b224c4e627a763e46963c480c18150b010921174d43353b651f515789858e3a562e9a926a6e6478843054607c4a42361a041d4f3d132f3f7167492505231937412d0f12070d160e24067e8a723393756b5d5244201c102c28323129276f638d455b596d7468949583797797817b4b5a1e87697353615c8058340814020a508c8286888b557d5f5e262a39999b,
0x9d434d17596f81876927473d3b65638d8b7d23140d16084018101a1315090b07191d4f560e2286767a20040a065e4a42120305020c8a7e7254511f2931959498918f49675f0f3084783c2d7353897f71615c6a462844706c7b57999b412f256b35111b5d759333213f392a6634508c826e6462521c484e4c68746d837977977c929a2e2c38366024455b554b5a961e3a8e852b0137323e26588088909c,
0x9e96466e64597977979594989c6054727e8a8e22162004888676627a4e9993752521035d526b5b45817b4b050b01471d1f4f65638d3937412b534d4967612f170c124218907884304810117f1b1c1a33510f09070d23918f89262a6c664a4c3836066a5e7468704456828c50583419145a323c2d0a023a080e241e876927313d739b7d8b3b352e9a927c805c3e402c285f552913156f6d838543573f719d,
0x9f9c90183c1e3a8e7a4e163e402c28466e0244481c204c22383458706c2a5a7884305460240e0b1f77612f319579836d657b6676626459131536067e8a898f9d713f03051108107c805c6a6832265e525d7567250d0c5743859b2b07041a564f3d3393996f63451b3921098d8b7d0f694b555f19737488862e9a924a9781879198947f4951272d41374701174d531d3b295b6b3523140a508c82967242129e,
0xa0949802524844434d53615c58706c180c102c28043b0b03053231474911195f55508c82965a565e7a763e16201c1b0d072b859b99933321276f0f14404c3822295b6b6d838b88746860817b756779953d2f131d4f4159640a628e807c929a2e2625232d73693c420645638d866a6e464a3a9e121e663408240e1a361509171f0137356577979d8f898a7e725451573f717f7d91874b5d392a4e308478909c9f,
0xa18b83859b9993757b57897f473132557d233729713f456365615c58706c18142844201c2622241e8769272d437a76524880675f73534d498f91989c9f8d392a065e5640866a1a130b102c2e9a924a7c6081979d9e8e620a111b15335d4b5a96828c503c42727e8a6634350312160d0704889038363a020e083e466e6478843054513b5b6b6d74684c4e0c1721094f41596f010f05252b1d3d2f191f77799594a0,
0xa24e423c500a96828c464a5e56596b675d75210c48807c7947010b35035751456f8d999315180604205889978f9d9e7a667b1b2b2937558b8395332d27393078a09b736d6563612f91415f194943444c24542a3f69879f811f171a134f3d3b3177855b4d0709054b0f141626341c38406870717f7d2325110810283a8a9c908874646e8e52763e0d1d535c6c8494982c2e0e627e7260361e1202226a5a3292869aa1,
0xa3918719131d3b3d5d693c32466a868d93999ba0144044523e261c1b45636577798385434d53898f9d9e96828c5028254947684c4a664254727e8a48308478646e1e3a36151860242909064e5a4b4f5181977c929a2e220a016d6f0f7d5f73745e0e565941373534028e627a1620170d080c120307111f232d337567805c58573f397b6c2a212f2b0b279f9c987071617f9495310510041a2c389088a18b555b6b76a2,
0xa490181f041d1a4a5e0624607c8048525d9f9c98706c7b8197957977615c5820261c1622363363656d5b6b713f039d8f897f94a09b999375256707126662767a0a0c4e5a2a39576f594f4b4119737d23055553434d493b5f5154423c3214282c2e9a92a28a7e72563a3e6a46969e8e85831721270901084044026e1e0e103d134529314737352f34384c687488a18b8d86828c50647884301b152d2b0d0b110f698791a3,
0xa5969e9d8f89858e807c929a2e8688a18b3b5f73693c18243084785a4b231416221a0e0b07050a828c504a9765638d7b3935434d49473d4f777983959f5d6ba391878151453f57585c61672f295b591715032d412b9ba0949844706c2a210c12207a626634191125131d010f7d3755717f531b0d09020428646e6a685e56404c382c10746d6f271f31337593994e361e3a081c48522632463e76a28a7e06425472609c90a4,
0xa6a4909c9891a30d0c484e163e494d437a2044404c687473694b878160543084785a828c503c32312724182a6c7071677593999ba0947f7d555b596d6b5226343a0e564f4737413d3315030876a2661e067e8a5d53111f7779838ba18886929a2e04120a62646e46281402090b016f8d9f9505132c101c1a72969e9d8f89858e807c974a42363822292f252117070f1b1d2b616563453f397b353b5157585c6a5e5f19232da5,
0xa7a36b13100c48525d3331473d594f090b0e29453f575154308478646276a28a7e0642666081979d8f897f71706c7b03085c58343a449894a01422200a043b5f677593999b7d7369879123356153434d49070d161c1b21111f18122a398d8688a18b83858e807c929a2e2c384c405672364e7a9e963c27241e2805192f2b1d251a3e26021741466e6a68745e4a508c825a4ba52d15010f3732555b6d6f63657779959f9c90a4a6,
0xa884785a14239187816054727593032f3f71706c182a0204103d53523a32160d0c15012b1d3b5f6761397b66a2763e466e64627a9e9d974a4c382c28444056828c5019550531290e0b6577794f47370f071296a52d0a081c11136b5b6d43351f20265e067e8a485d2125333034585c6a687473694b4159574e996f634524221a1e3c42362e9a927c808e85898f7f1b174d495127099f8d8688a18b7d9ba0949583a6a4909c98a3a7,
0xa9a18b88a4909c9f090c305c583426110519736987816036151329453f2f3a52763e16120335232da5963c484e2a6c7044201c10043b1f7779959765638d6f6d5b559b9993757b393732a09498917d0f074947313d531b27575983a6224c382c2e9a928640565e74686a6e46414f1d0b0e0a021a285f51337254424a7c808e7a9e9d6ba3a76167174d4385898f7f710d081418241e4b5d21252b01067e8aa2666264508c825a7884a8,
0xaa6e644137237d9b5532a0783c2da596464a0e0a7a9e8e62521a2e9a926a224c382c40140f1e5a4e99938d636f81977c805c612b178385436d73198769271536a6a4909c9f09054b918f494d53477f89265834508c828676a2a884302a39a7a3252820041f29240616080c03666c186054514f565e5f676b9d717068949844020701135b3b657b755d3d9531332111352f3a3e1242727e8a481c107488a18b1d0b0d1b453f57597977a9,
0xaba5965a5659646e463e2e9a924a66424ea2a884783c6987914137477f897365776167757b6c70684c382c283214160612202b2d151b27181f237d55508c820a628e9e9d8f494d538583794f2f293101131d6a1a250719033534305c58570c02050488a4909c9f5d4b393f212a1e0f111c268a7e7254515f3b6d5b4581603633090b3d10745e7a43170d0e082440443a5248807c97958ba1a9a7a39894a09b99938d636f716b768622a6aa,
0xac9e3a1e21253e161c1b152729473d738985535c58573f2f3534664254721a52562e9a92868d636577794f6171706c7b4b239187695d9f95979d8f7f7d9b41462814402c384c4a7c808ea6a4909c18090c067e8a483c785a828c50192d0a207a6276a2a88430246081511f310532265e746894a0aa646e6aa9a70d030717024498a36b6d838ba188043b0b11434d495f677593996f595b554533364e2a3937012b22100e08131d0f1296a5ab,
0xad6b25071d535519230595794f5652aa6e46282c383660544266a2a8847864627a8ea6a4909c9894a09b7d5f67172103272d4b098d63657761719d9e96a5ab9f5d1b15135b6d010f397b815133314737353b8b8385897f8f494d430d0b110a02164e302a6c7044200c121a1c08763e40240e3a2f34508c825a1e87697374685e6a72759399573f456f593d4191a3a7a9a188862e9a927c974a4c222b291f04183c488a7e0610143226585c80ac,
0xae7e8a5d1b1c52263e4696a57b6c7058573f032109021783a6361e3a2a390d615c6a68746d5b3b35110f141890a438201204285f7d7f716b76a2a884786f597977979d9e7a5e32224c4a7c929a2e2c13150b05312f4f1d1f010a828c503c2d434d53897365638d9f9594989c607254303408161a103d412b858e80ac88864047372945240e060c4844565a4b335181ab2769871923918f490725677593994e426662646eaaa09b558ba1a9a7a3ad,
0xaf9b557d736987919894684c382c135b6b76627a5e6aa9a7615c58576f99937572362229713f4581aba5963c1e241814a0aa646e463228041a10746d3b330f07094f56828c501911494d4335031b0d25a3ad2f675f511f0b0e161705020c151d0159413d3195797765638d9f272d2b20120a2e9a92979d9eac807c4a343a083e408688a18b83a6a4909c6066a2a884305442067e8a8e8553898f7f4737234b397b6c7044481c26525d212a4e785aae,
0xb0ae9c90a4382c1026121a33636f81034524273c96a5ab9f95797761656d5b59573f2f292b398d8b83858ea6224c4a0e16201c526b76627a828c5034585c6a6e462864aaa094685e5f7d0f211b7f8f898a7e061e3672607c80ac9e3a3237352567493e304e2a02564f09131da9a18874736987919844485d53551997929a2e8640471107040b0523145a7884a8a2666c70719dada3a70d1f5154421815174d433b3d3101080c0a2d4b7b7593999b41af,
0xb1af9b999375253e323a3606101c164e2a12040b1f656345555b6d735f7d918f7f110a6428051987690f39374159471d131a0e026eaaa68e62666c7ba5ab9f9c183c4254726f573f710d14080c031b2b07098d86767a20587098805c61a7a3ad9d6b671715335181604844433b494d53858379958ba1a9774f3d312f35232d27215d522689977c929a2e4a5e7488ac9e96466a6894a07890a4382c4056828c50343084a8a28a7eae5a4b1e242901224cb0,
0xb2ac9e9d03816f727e8aa2a8847864414f1d191f2305133d47290e026eaaa094687488a1a9a7a3ad6b5b5917162658805c080420121a4a4696666054423c2d0f066a224cb0ae86828c5055534d493e320a62767a43110b100c0d09153331958b3b35370107256779836d7389977c929a2e5e565a1e4ba5ab9f27514524402c28141830343836a6a4909c9844706c7b75211b1c52484e2a3a8e852b393f2f71617765638d93999baf5f7d7f8f9187695d57b1,
0xb3979d8f89858e807c4a0e0a22101a3e46285faf9b7d37474513239187817b4b69733d959faba52d151b535c5834020c212533313b51273c7884a8a276627a20042e9a928688a18ba9a7a3adb19993755d523a08141812161c488a7e0624290d0109070b05174d43449894a032265e56402c384cb0ae5a1e2a4e364254726f8d6365351f77794f61676b6d74686a6eaa64412b2f3f035739300f1d1911497f71706c66609c90a4a683595b55508c82969eacb2,
0xb4969e9dada33523053d0b07126634585c53477f8f898543414b5d9f95311f09032f6b6d5b557d8ba1a9a77176627ab2ac88041013250d1b152724303e080c481c265256023a44706c2a1e0f37191d011a2e9a92974a4cb0ae9c90a4382c4014184254607c808ea68379776563458d8622290e067e8aa2a884785a4e16202b393f57513b3336726a6e46285faf9b9993757b816f594f6167494d17b121110a828c5064aaa0949891876973745e68323c2da5abb3,
0xb5474f91876973745e325a828c50588088a18b7d1d1329011f0d054b335d7525117f713f5739450381abb3ada3a7a977979579595b6b525672607c929a2e0a0b276f7884a8a28a7eaeb04c382c2804083e4967612b171b150c302a18240602b2ac9e9d8f89261c103d312f195f3b515442361e3a7662666c7b35344a466eaa6441af9b55372314a094987044207a8e8583a6a4909c9fb121090f07121a160e228640686a5c534d436d65638d93994e483c2da596b4,
0xb6b2ac9e96b42844521c110813151b211716145a1e3a34352f67808e85898f9db3aba52d0f302a1226585c61a771706c66607c97929a2e4a65771f2337190b0905070104200c3633638d8b1d0d25a3918769735faf9b7d55320a02100e24181a22a683794f56828c503c4254727593996f6d5b29453f03279fb1ad6b76627a5e74684cb0ae067e8aa2a884784e485d4b392b41463e6aa9a18886402c38a4909c9894a0aa6e6459577b8151494d433b31953d537f47b5,
0xb7759399b1ada3a7a9a188746894a0aa6e647884a8a276627a828c503c182408111022201f3b0b192d23352f2567807c605442067e8a0c481c1a02030131292b4146320a0428b496a5abb3b57f71706c7b4b5a141612265e4a0e0d070905174d4385898f49514581979579774f56596f6d5b557d9baf5f0f211b1527573f3937473d132c2e9a926a723638a4909c9891871e2a303e4086aeb04c4e6634585c61531d33636573695d9f8d8b83a68e3a44526b9d9eacb2b6,
0xb8a6a4909c98947f47012b295505959f09394b4f79771f135b6b67755d535c3e76a2a884786f8d7b666c7044484e7a62646eaaa0325a828c504a7c97929a2e56596d838b7d9baf5f5181456365610d0f1517190311072f3a9e96b4284641372391871e2a211b305460240e08041022382c1a1c16202652b6b2ac808e85898a7e0618423672333d737488a1a9b5b3aba52d3c6927313b0b0a120c02144086aeb04c685e6a1d25a3a7713f57583435434d498f9dadb19993b7,
0xb9af9b7d91871e5a14a0aa6e4628b496a5abb35b6d43353b3d73657779838b1d151b300f693c32312724080256828c5064627a20161c2689858e807c10040e3a3e402c384cb0ae86929a2e3633638d392b29221a18122a4e0c485d9fb1ada39844706c7b816f7884a8a28a7e065e4a979505412d4b4f610da7a9a1887468947fb5475311212f072575726a5c5834191f09010a0b0393b7995759174d498f9d9eacb2b652766b13233755453f71675f51544266609c90a4a6b8,
0xbaa4909c989468745e6a2226325aaeb04c20160e0401070876a2a88478640a62666c704452b6b2ac807cb8a68e852b1d132f3a9e7a4e0c1503067e8a898f9dadb19993b7a7a3917d73054b5d481c1a250d0f30544236601e28b49612110b091f192924182a211b273147537fb5a9a18886929a2e402c38344a97b35b6b71555f67757256021014233735656333513b494d1741af9ba0aa6e463e5c5857393f456f596d432da5ab9f953d4f617779838b8d7b8187693c508c82b9,
0xbbad2f6b5b6d434d495f5e6804887473050b11072521171f1d012955713f4524186c704452b6b27a8e8a7e061226202286402c384cb0ae9c6066425451276987917d7fb5b39d8f89852b2da5ab816f7884a8a276626441371914160d231303151b1c483c32313b35a3a76139099fb1999bafb9828c50343a3e466eaaa09498020a085c58577b8d633336726aa9a18b8395794f776597929a2e4a0e56593d47535d4b5a4e2a300c1e0fb793756780ac9e96b4281a107cb8a6a490ba,
0xbcaca4746d736597958b292719b9af231d1f17118f89575145150f1428323a362c246f8d635d333d134f4191879f817b756b5967615f5e4a7a828c1c085c686a9294846c585088909cb464aa6e56a6b8b0aea24e763e8622423c2da5abb3b5a947404c7c1038547e0e0a061a524480988e8a662a1e0c252b3937010b09054b559ba0787d7f494303352f073f6993a870620204342e2612b29e9d3b5b31a19ab6465a96ba726048301820161b21b1b799a7710d4d5385777983a3adbb,
0xbda17797a9a7b7998d3331afb95f5e563d0b27ba7252766a6860483039292b615385bbadb19f874b5537412f917d736d655b62468c70586c5c4c7c7983958bb5b3aba59ba0785a3282968a667a4a1820042e1a86929ab6a88494982c36062a26b29e8e8044433b3525a39d898f497f71675d6b757b1b210f69931545636f81514f5947403834a488909cb46474503c2d23074d3f5703120e7eaeb0b8102224140a1e283aa6aa6e020c0d1705191f1d1309011108163ea24e42541cacbc,
0xbeaa6e64b49c8a9690886d65638d99a77f615c68403ea2aeba27242c2e9a7e726048301b3929221014040c1206454b55329294bcaca4344480988e3a281e213f4d531d4f3d415fb9af8c829e9d8f494a4cb0b8a65659477d739ba078846c588997a977859369879fb1b76f81abb3b58b83a3adbb6b755d57511f20160a081c387071677995912f02521a7c74503c1819370f1533313b4335110105030b0917130d2b07b646620e5e667ba52d232526b27a76866a5a4e42362aa8545ba1bd,
0xbfbbada3838b292b2f020a04686a6e827a764e12427260484b2d1937395d636f8d45512781aba59ba0785a3228201c8c464105550d130b656d6b6771617f7d91afb95f73b3b5a99795797c80982c2e0e3133361e3c50586c84945c531d2369879f9cb464748840240616141009030f01474f3d59565e4a4cb0b8a68622928e523ea28a662ab60715bda15b3b358f89573f9399a7b7b1757b494d85773854a870629a7eaeba9690180c25111f439d9eb2263a4434a4acbc08301b21171aaabe,
0xc06c84a2aeba42726eaabebcaca4889096668a0c0d1676629a7e0e311f3b5b5967a7b7b1755d334b2d0f141d2b293719181022064e45151b03070b132523050927399993bda19f87914121171a7c7995833d56a6b8b04c4448609cb4647450585c680402526b352f110a464a7a5e6a86928e80989430081c8c82325a1e2ab6a85424403e269eb21220283a362c2e343c78a09b7d555385773870717f8f8997a9b58b8d6f81a5ab7b57514f47016163656db3735fb9af693f4d49439da3adbbbf,
0xc1b9af8c465aa28a96909c726f717f8f97895826b2b62aa830322e221620183c50886d6b672f4f59798395917d558b9ba0a4ac98807c7464b487757b93151d3d565e424a1a026e6a68701c35345c53854d3f512d332721252b0705190b1041615f1f13b5a97738313b6563bdaba5818d45475b2337391b173a8e524e767a9e8273b311030c44434957694b5db1b799a79da3adbbbf9fa101060e0408bc948454242c28140a1e0f09290d3e404cb0b8a6aabe86929a627e36486078aeba66126cc0,
0xc256b8b0ae727e9aa1bd93151b252b291d224a1a2e2c242721414f596b755d638d8b833d332d23466252767a826e6a5e66ba965a1e3c6cc0a884a28a2ab6b2ac1c34588997a9b5b3aba54b559ba0787d736d655f617167051937474c685c94928e9880480c4420120e16022f110f09037b816f51423660545b7738704d53433b9da3ad1749358f7fa799b7b19fbfbb8507313f395769879195797c10130b269e3aa68688a474502814320aaabebc08403e0d011f0406454e3018909cb4648cafb9c1,
0xc363010b263a1a7c4c16080a12180c1e96ba668a726e02526b59794f5181a5ab7b75b1adbbbf9f87918f89497f716fb799a7a9b5b36d65979583a39dc1b9af5f5e2e3e4e065a78a09b8b55322240477d73828c70621c0e10041424301b454b6977854d43033534204428053b5ba1bd938d33133d25232d1911211f291709150f0d1d532b37beaa64b43c5074a488909c604880586cc0a82a364254382c988e9eb2b646412f07313f3927575d67615c68b0b8564a6a929a7eaea28494bcac7a7686a6c2,
0xc48c829ea6c2b8b0ae7e627068604844202850584a4947596b6d73b3b5a99789855b77794f53557d7fa79d8fc1b9af3129174d3fbdab512d23466e8e521a22242c1c342e747c80989492b21216767a7b573c4b4110141d4542965a6a86beaa64b49c8a3a321e4ea284392109133d338d6f690f78a09ba5819fbfbbada3a19ab6a8c0185438403e26252b3701045e0e022f67710d0b195f6563615c4c563672ba271f838b959187991b152a666c9088a4acbc08300c060a053b3543110703935d75b1b7c3,
0xc5c37d9ba07884a8c06c66ba726e561a10180603073f57699399a7b7b12127514f413d3b0b0420283a3e2e4222140a829690886d655b8589978f7f617167596b755d4ba5ab7b816f0f1973b3b5a977a1bd15458d63010811431f290d0e7e2a1e12267a764e52621c16020c09174d312f2b3534a4acbcbeaaa6866a5a32304844809894928e8aa2aeb0b8c25e4a49471d535c684c7c7983958b5505132337391b25a3adbbbf9f8791afb95fc19d9eb2b69a468c64745058703840242c3660332d3cb49c54c4,
0xc6c25e0e16204448601827baaeb0b8100b3b4353557d78a09b73828cc4b6a8c06c84a24e421e96908874a4342e1a56523e86928e9e9dc1b9af6977a1bd93855b4d3f212a264a7a668a9cb4646e72362c24300c12b2acbcbeaaa63a0217adb1b73999a7717f76627e9a46231c5438705889978f354957035d675909066a5a3228140a503c2da581511f29312f610107151d224068044c7c8098945c2b1b0d0811134f7947a9b5b3ab7b754b8791958b8d9fbfbb6b6d655f1941370f0525a3833d33456f63c3c5,
0xc7b3b5c5c37d47a9978f89857738466e6a5a78a09ba54b455181ab7b755d67595b2305414f79833d3b1f310137558b9591879fbfbbadb121251713332d19140a040c0210223e0d1103352f070e064e422e32161c08406870717fa7b7998d6f636573829e8e8a72361a7c4c4420283a2a12260b1d2927090f151b393f6957494d629a7e546048805850746d88a4345c2b6ba39d4353615fc1b9afa1bd93a8c066ba961e3c6c84a2aeb0b8a6aabebcac7ab2b6c48c64b49c901830242c989492867652564a5ec2c6,
0xc8a0785a32beaa642c38408850283a36566e829eb2b6625b4d43494a7aacbc94988e805820083e764e425ec2a6b8b0ae727e9a866a9222262e34a47404181013251117211b0f1554c48c460a1e2a30240c02061266c68aa284a8c06c3cb49c9096ba27291d0d0b0509072f413d59474f797c4c44521a16145c2b352d73656d6b677153617fa7b7998d633395838b9b555f19b9c18f917dc3c5b5a977978985bbbf9f87694b486068701c0e313f93bda1af2337011f3b9da3adb1755d035739456f51817ba5abb3c7,
0xc9bfbbadb19f8127396fb757519096ba66c0a8b6c48cafb95f5ec2c6026e4662767f7d558bb5c5c34b5d751b09053b65739ba5abb3c7c19d431f833d2f250c03120e1c20820a5064b43c78aeb0945c6c848a1e0f061521339597778553612b356d74040b192d8799a27e9aa1bd638d933f6923070d1101131a2e3e3a1749898f914137325a36729c2c386a9286beaaa6b8564c167a7b4547a9a76771314d5b5424141d29281018606870584a22422a304e48443426b29e8e52a36b594f797c8098acbc084088a4a0c8,
0xcabebc9498808e8a9cb4646eaaa656596b677170686a5a9690182034a4887450c8c06c58898f9d9e82736d6597a9a77f7d555f5e7a7b75b1b79939451d2292869a7e54a8b6c48c1cacb212423c2d352b3729313f4d5b23131527332f0702060e0b3d4f516f635d57697785535c61010fc3c5b5b3c7c1b9190a262521171b3024400814323e76161a1e283a526266c6c2b8b04c041f110d433b05090393bda1af91874b4146382c44486072baaea24e2a362e4a4947797c100c8478a09ba5ab819f8d8b9583a3adbbbfc9,
0xcbafb95fc19d9e2620040a143cb464281e028e80982c1c0e2e3e52565ec2b8b0aeba424e0612b2ac7a826e723660484b755d393f07118f35497f766a4a468cc4387062b6a82a7e9a9286a6aa1a3a161b0f19412f676171532b37559ba0c8c06c5850747c100b01638d6f51451d2931a1bd159399a7b7b1ada325235b549c9018244c4434a4886d6bbbbf4f590913838b95978985777947a9b5c5c37d918769577b819fc9c7b3aba52d73653b3d3327030d05174d431f210c085c6840223230785a9666c68aa28494bcbeca,
0xccbc08103831335d030d01052325260b099f87917d55321e282044480c047450c8a07884a2aeb04c7c8098949286a6b8c2c6cabe370f19413d2f4f5947406860727e2a5415070e0aaa64b49c9088a4ac1c1a060217677977858957394551816f7153615c2b356b757b497f8f11433b2724143c96825e2e2c1383959765c7c9bfbba3adb1b799a7a9b5b3aba52d4b693f4d62708cc49ab6a8c06c583430184a226a5a466e8e5256363a8a66ba42124e763e167ab29e9dc1b9af5f1f211b1d298b9b736d5ba1bd938d63c3c5cb,
0xcdbbbfc9c7b3ab150f050d2517090c031b30246f819f8791958b83a3adb1212f0222928e98945c4c403e52621c70686048807c794f130b115127292b07191d1f01638d99b7a7717f7d9ba5c3c5b5a9978f8985cbafb9c19d9eb2b6a8c06c58202814a0c85064b43c7884a2aeb0b8103877a1bd9369235b544218909c8a2a0e124e76868874042c1a167a264a653b313f573945473735497b756b6d732d333d5956a6aa6e6a5a1e0a968232becac6c25e66ba727e9a2e34a4acbc0806363a44434d5361675d4b555f41468cc4cc,
0xce5e0405010d0f6f2406122a150e313f6957899d9e82736d88a47450c8a09ba5c37d7830341c1a2e22141d298b8379590910131716028e5256c2b8b0ae72ba9690182026586cc066c68aa284cc9cb4646e6a764e5a463877a1bd938d45332f4f511125a36b757b7ab2acbc0807030b190a1e0c4860362c404c7c809894cabeaaa686929a7e543c424a65635d67615c6870a8b6c48cafb9c15f1f433b3d41919597c7c9bf9f874b553228443a3e625b85532b3747a9a7717f498f352d234dcbc5b5b3ab8127211b3999b7b1adbbcd,
0xcfc19da32505231301374191af8cc4cc84a24e060f141c547e9aa15b594fbfc9c7b3ab15bd933f5751458d63654a4c4047a9b58b9579833d563a160d293b434dcb8589491135032d4b33603672aeba6612262e0e2aa8b6b2aca47488901820586cc0c8a0787d9b55531d0b6d735fb919172f022224273999a7b7b1adcdbb6b67716f819f876977978f7f61c5c3a5968ac6ca94982c4448807c1a10090c9cb43c500aaabebc08041f31072b5c34301b215d757b7a829e8e9286a6c2b8b0687038466276523e325a6a6e64281e425ece,
0xd0b8b0685c6c664e52444880988e9eb2aca4747c79775b8507b62a12022f2b53554b451b030c083094bcbecac6c2ce5e044c4a2658342e1a56a6aa6e64b43c1e0642baaea284ccc49a9232162028500a0e7e726f0f0111514f59091018609c8a9690886d65735f19373921250d434d232da5c3636171a7a997c7c1b9afcbc5b5b3ab817b756b5d67053b3d41cdadb1b7998d93bda19f8791958b83131f313f69150b358f7f491729471d141c708c827a7662463854a8c0c8a09b7d785a6a22863e3a362c40242733c9bfbba39d8957cf,
0xd1bfc9c7b36d3b352d4b757b575d6bbbcdada3250d553230242c281e0f15bda19a7e5460480c3c50c8c06c585c949286889096826e724251456f715343444c47a9a7b7b12139998d9385cbc5b58b839597899dc1cf8f497f7d37231c2a120636332f91879f09011f81aba5c363612b1b03110b0e31291d134f413d59563a26468c70a884785a6a76523e4ea28ac6cabebcaca4747c1a0205677917074d3f69afb95f19271820084022160a0468b0aebacec25e2e3438775b62667a4a65739ba01410b8a6aa64b49cccc4b6b29e8e8098d0,
0xd2963c7884a28ac6ca160e56c2cebaae7e627686a6aabe377d55531d1b172111352d73825e6a5a460a124e3e22021e4b05010840387068b0b8d0988048601820342e04061a10283a3214191f433b0b13833d4f595b54a8c0c8a09b8b9597a9a7b7998d9f8791415fb9af69575127090f0d0715bda19a928e6e725244945c2b6ba39d8985bbcdadb1755d636171672f25234dcb93030c1c8cc4ccbcaca47450586c667a9e26b2b62a30246f81a5c3c5b5b3ab7b497f8fcfc1c7656d88909cb4642c36424a4c7c7977313f3929474533c9bfd1,
0xd3d1a97738c49ab6a8547e2a4e06020c25a3adcd4191879f21335d75b1b799a77f71535537354947595ba1bd1593690fc3a52d4b488098d0b8b0aea284cc24223e86926a6e8e8a9cb43c14101890886db3737d9ba0c8c06c66c6ca94443a361a01291f17050903577bab8127393f31234d708c1c070d433b9d9eb2aca434040a12164c4a7a82321e4251456f8d63655f190b134fbfc9c7978985bb6b2b5c612f677995838bb5c5cbafb9c1cf8f112028642c7c745058262e5ecec2a6aabebc0840686072ba965a78301b1d3d565276620e46d2,
0xd4bcd0646e02521c200a827a62761622243426061e87914b5a565e7eaeb0b8c2ceb3c797190fc37d3741cdbfd1a9a7a30d25bbad9d6b75215d69577bcf8fc1cb958ba19fc9813f2f3d3351494d534745150b0703117f71675f614f590109392bc5b5aba59ba094cac68a8973051b272d6d7488a44c3890ba363a2a66124e0c1743353b1d29311f23135b55508c7c80acb2b6aaa6869a928e8583797765636f78d2969e3e6a5c5870984068104860a8a2be32464a0e2e2c9cb43cc0cc846c44281a7242543018040814c4c8b9afb199b7938dbdd3,
0xd5cfc15fb9afa1bd934dcbc5b5d3d1bfc9c7976573b36d0b3b3d414f79775b625244945c6c664eaebacec25e42543810222e3e26020c121e2a7ed2690f14040163c3a581ab150e160d17adcdbb25051309596b35430306458d99b7a7a9474cb0b8a6868890960a323723078589494a561a1c084024276f51118f912f211b392b298b9583a39d9e828cc49a465a78a09b7d554b879fb1757b7a767f716761531d191f313f575d332d3c34a47464b49c6036726eaabecac68aa284ccbcacb2b6a8c0c8505870686a928e3a2820183048807c2c98d0d4,
0xd6ba363a2a305c6a766264b49c6cc0a884ccc4c8a078d2965a828c50284641593d83a6aab6b27a9eaca490382c7c4a65638dbdd3d1bfc2cac68a7e726e1e213f2f3147794f77979da3256761a7b793333b435799b19f817b391b05323e12201c1a565e7468947f715545515fb9af9b85bbad6b5b1308343c14402e26272da5abb5b3cebea2929a86ae1842542460660307114989c1cf8f9187c9c30f156f6dc7010b040e293723190a0610485d6973cd7d8b95cbc52b534d17164e228ed09870588088a1a91d1f350d025244d4b8b04cbc0c094b75d5,
0xd7cdadbb85c5cbc1cfd593b70fc38719143c5034264a565ece92a266969e8e524880585c301b1cacb2022a366054424e6276bebcd098a30d1f1783797765638dbdd3d1bfa9a18bb5b3c7c9819f27182e9a8688403e32167a826e726ac2a63ad4444c2028106870713f2f132c24220e067eaeb0b87c8c64b49c6c7b57695d333d596d74a43890bad21e5a4b756b25233747534d49675f514f41460a2da59b73899795ab150c8ac6ca9484a8c0ccc4c8b9afb121093999a76135439d8f917d7f11121a1d2b0b0304010807053b31295b55456f78a0aab6d6,
0xd85442666c7098d0bcd444481cac5c6a3e627a26b6b22e2c403890bad2784e3660b8b04c7c8c50588067757b353747b57f534d4989733d3b33c987693cccc4c8b9af914f514539212a3a76beceb3aba5c37d9ba0685ed6a434301b150b090216141022929a8688a18b1d292406ae7e726f8197c701113195cbc52b25bbbfc2a68e858379596d2d279f9cb49646414320180c8494cac68aa2a8c0c18fcfd59399b7b15717130d05281e5a3252aa6e647404120e561a4a65771f5f555b6b5d638dbdd3d1a9a7612f713f030f4b231907080a829e9da3adcdd7,
0xd9d7cdadb39da3bb85434d5389739b7d2314444c645088a18bd3bd8d63650b101a0e24183c741c947f8fcfd57ba52d4b553741af91b9c1cbc5b5ab95837977615c6a5e68402e3e3054424a564fbfd1a997c7c9c3871e122a667a6276a24e999375723638201749473d3b6d59132c04ac9e96b42805251b2b1d016fb1b7a70d716b5b453f2139351f5f672f2931110708d098705880480c8478d2bad6ce929a865a4632160a192715030f695751819f5d33090602b2b62622a6c2cac68a7eaeb0b860a8c06c9c90a4343a528e6e828c7cd4bcbeaaa0c8c4ccd8,
0xdacac68a4844145a96820a0418090fb79993d5cf8f9d9e3e49670708d06441011a1c747c8c50bebc4cb0ae7e7212032d151d130b27061b114335a325755d4b230502b2aca4a6aa6e46322e26b6d6cec26a68a0c8c4ccd8545c61534d0da7b99198948478d2ba9038402c28b49c60b8d43a3424304e525e4a22869a92a2a8c06c2a66766b5b653b5fafb1211f2931473d100c202b1757693c1e4236560e167a628e85c5c79781c987193755c37d7f89c1cb9579774f516f59836db3b5ab9fbfbbad2f3f71705880888ba1a9d1d3bd8d336345397ba59b73cdd7d9,
0xdb33603648802f9195838b55532b3534269e8eb6b2929a8688747c7977315b653b3d564a5e8232224068b0b8d098ac7a767fa7b799932a3094bcd4444349172928145c4c47594f415faf8c46237d37395d7bd5cfc1b91918103854c4cc9c90d824272d87b43c4b458d81513f5789854d0705030f1b756b6d0b1d15060c1e96d269a5abbda19fbfc9b12109131f0111201c083e160d0e6266ba42ae785a6a6e642c25bbada39d8f97a9d1d3b5c5c3636167716f727ea2c6c2a6aabecacbd9d7cdc8505870a8c06c848a3a524e1202040a1a2ecec7b3739ba0a4d6da,
0xdcd4d00804208232559ba014191d4f4779838b9597a9a79d8958802f3d595b3b656d358f497fc5b5d3d16f51631b1612060f392b37bebc9498aca48890d8b0b8102829314d3f575d4b415f732d23697785937b7acac6c2a6aa9ab6dad6cebaaea28a8e9eb292221a1c0c25112115bda10109034353615c684c4a563a443438c48c70710d3e402c7c742e42181e3c960a26465a7860cc84302a7ed2a8542436484e76866a6e6450c8cdbba3ad17131f81a5abb3c7c9bf9fb1b79987b49c7252620e5e66c06c756b670502070b2745338dc37d91d7d9cbafb9c1cfd5db,
0xddd3d1bfc9c7b3b5c5cbcada6a9286beaa0a2625212a8a8494bcd4d0982c2810b8a6564a2202045e4218155b773840474cb0d8cc9c72361e5a468cafa1d9074d0d11511f0b19141d1b3f93bd7e9ac4b6623e3a9eb2d6a4ac7a76528e802f171309594f797c7488906c754b87b43c3435497b450f05030c060801636f81aba5c3b7a77f615c5850646e3282201c0e12161a2ecec2c6a29939292b37413d839597a99ba07896d2a8706860333171538589bb6b675db1ada39d3b6d65737d558b8d9fdbd557cf8f91d7cdc8c06630245469232d27baae4e4844435fc1b9dc,
0xde4e76dad6cec7b3b58b8395918fcfc15fb9afa1d9d7cdada3bb6b5250c8dc8c4641100e040b3d132c64b48775b1b76f9fdbd5a5694b559b736d659777a9d1bf4f5909010528442034a4ac9894bcd4d0b8c2a6aa9a7ed2965a0615bdab7b03183c57818d33c95d6761c57fa79993a83039840c60729c90d8241b3f4d7038312f114349899d9eb22602229232becacb85532b1d45474088866a6e8eb62a42aeccc4545b6266bac06c4880585c68b04c4a561a171612a28ac6363a3e080a827a5e2e747c7929377d78a014192d27211e0fc363511f3b3525231c070d71d3dd,
0xdfd9d76987c9c7dd9dadcd7d1d07174d438379774f2f6ba3a7a9d1bfbb859bc5cb9531321676dad6b6261220343a0e56402c0401066a5c617fb5ab9f213f710d0c84783c48806749898f919802081022389088a18bd3bd8d93994ed2ba422ece5e747cb8b04c640a1103c35529456365733d532b41afb9c1cf7b35374759135bb36d6f0f15dbb15758504a1a466eaa8a8ea6a4ac9e7ab2c8c4ccc0a8a26660362a5a1ebebcd0d4dc8c82869a929781271b39b7d5755d4b333b5154d83018241419232da596b4285f1f090b05253e62521c94a06870446c9cae7e72c2cac6de,
0xe0d8543c1ed2784ede026e642c2408032d575850c8c4cc8494a0aab6d6ce929a2e3e76627a8e8048609cb496baa4a63a320a010b273111350d43170c44144086828cdcd4d098706c66c68a2a5a067eaeb2dacac2b8b0684c7c748890383672424a466a5cac9e120f1b7b752528041d07191f210915333b3d052313b35b29979ddddb8385bbbfa9d1d3bd8d8ba19fabb595cbc1c0a8a2bebcc52b220e101a16201830341c525d636577796759565e26898fcf39375545477f7161534d495f7dc3a59b9993d5b7a7a3ad6b6dc7c98791b9afb16f51813f2f414f4b6973cdd7d9df,
0xe1dfd9d7cd7d9b99a7719d6badb1171955c387c9dbddb3c797777995cbc5bcbea2a8c0c1b9af91a3bb8589736927211e2a39b793d5cf8f1143353b3d3132825a463e6a5c5460363840242c285f514fbfa1a9d1d3bd8d63654a3a44565e524e4c68743c342022427275256761534d0d09101c48301b1d8b8890a4ac807c8cdcd4d098706c9c9f5d4b2d2b292f3f0315331a869a920e0b1f180c085064b496d2bad6ce2e041266620a0523135941370f14c4c8a09484786f57582616767ab29e8e026eaab6dacac6de8a7eaeb0b8c2a6836d5b45817ba5abb57f4749070106ccd8e0,
0xe2e0c48cdcdd9d4303213f4d70716f72bac066c68a2a1e4251812709292814a0c850646eaabeca949232221d4f5361dfd1bfbbcdd79187b49c9fb1c9c7ce5e6adad6b2262008bcaca43444d4d0b8c2a69e8273b3abbd638dc3a59ba9a77f8f97957959672f80988eb6a8d2de4eae7e6252563d656d88747c100207d98589585c4c161c23afcbc5b5d38b83132c250c30486c90963c7884a25a464a7a76869a2e1a0a1206014749577b9369773831a15b5415332d1941377d550d0e041824ccd8b068403e3a36605d6ba3ad17050b3b1f5fb9c1cfd5db454b751b99b7392b35110fe1,
0xe3cdadbba30d07392a664e224c010525677995cbc1b91f3b1d1317193404746ddddbc987c3e1694b7593b7b19faba59b99c5c7593d3147295b452454726f638dbdd38bb57f898f91af414632145c6a5e424a97a9a1bfd1dfd9d7377d73532b2f3a366081037bcfd5573f71a76177650b111c1b152d2335494d4344d4dcc8c4cc84a8a23e1a022616120e2e9a864068a0aa8a52627a76927c8c50bebc949870582008d08e8583a6b8b0ae9cb4282c38104880ac9e9db3cec2cac6dedab2b6d6a4ba9088e0d8300f3327215d6b555f514f56820a1e6e640c09186cc03c78d2965a067ee2,
0xe4c0a8a2768688a1bfd1a997c7dddbc9099f211b5352aabe929a2e0298706c84cc9cb43c2d0a64784ed2ba90a4a6838b8dbdd3a7b79399b16f634506181a131f777995abb547594f3d2757494d436d65615f513b334b2337410507124266627a26205880ac1c947f7d73747c8cdcc8c41416ca3e5c30d8e0e2ced6b6b2dadec68a48443a5636224a0e0da39db35b5550083438100c15033f2fadbb25352b9ba5c3e10f695d6b75d5cf8fc1cbc585891131011d0b0454241e969e8ed0bcd4b8c26a5e7eaeb04c402c28466e726068a032825a2a397b818791afb91929176771dfd9d7cde3,
0xe5dddbc9c76d6f514f77794749e3cdbfd1d3bd8d6345397b35030901151b27217525050b11131d290e0d4d532b072f678058709891a36b5b657369871e6e323a2a8aa2929a86825a466a7662528e9eb2ac5c0824181028201c340217195550becee2e0d8549c6c8494a09ba5c30fe1d7d9dfadbb8583a6aa64b49612727eaeb06874a44c389078d2ba667a4e48303393d5cfc189260a06360cbcd0d4dc8c7cb8c25659573f8160a8c0ccc4c8b9afb199b7a771615f7d37414b5d3d313b1f2314163e402e221a4a9795cbc5b57f8f9db3ab9fa1a98b88042c44432d3c425ed6b6dacac6dee4,
0xe6d24e999bafb1adcd7d555b6b5d3d0b2b85bba391b9c1cfd5b7a7a9bfa18bb5b3c76ddde3494d17010906cc68a014c4c8dc8c50587098d0d4b8b04c38a474043b430393756761712f3133302a661e0c213f819faba57b6c5c3402564a42ba907884a8c03c690f1b1d0d16261c5253732d19138379472757596f15363a767a620a08242945dbc987c3e1d7d9dfd1d3bd8d6365351f233732be929a86aea23e220e1ac26a6eaaa68e807c6048102c2ecee2d6b6dacac68adee4acb2825e7e7212189cb4642820444088e0d854515f410595cbc5bc947f8f89112507394b5a46969e9d97774fe5,
0xe7db83a6565a326e46282c3820440c150b0e10186c5c4c4a22866a5e2e9a92a276becec2bfd1dfd9d7cde3ddb3aba5c3031b1d5311260a7a6266427233c99fa1a9b58b3b313d474008062724455b290905072f67a7999b85bbad1317016f638dbdd3e57977657b75252b0d0252aaa09495cbc5c76d737d918769e10f3735434d493ecac68a8e9e9d8fc1897f614f5957b1b793d5cf393f71705850554b1e191464b49c54d8e0e27eaeb06874a48880ac041a1c1612963c34e4dedad6b6b2828cdcc8c4ccc0a884304e2a211f232d41afb95f5181977cb860485d6ba398d0bcd43a36ba9078d2e6,
0xe8e6d2ba72969e1211352b0b131f09393f2f07174d43531d7dc3e1695d576fb19f8187c9c7b3adcd414b45150c84a8c0cc9cb43c481cace4d4dc8c64789038a4747c929a86dacac6de4eae7e8a66345088e0d854603642182e26d6b6b2826eaae2cebea23e3a161ac2a6b8b0684c5c8058200a01062a5a14c4c8a09b99b7a96a4a46283024299777616779595b6d732da5abb547273d3b33313222021e2175d593039d71555fafb91937239198a3a70d1b0f5149e3ddd3bd8d63654fe595cbc585bb256b7662525e7a8ed0bc947f8f89c1cf7b6c7044560e042c40081005d7d9dfd1bfa18b83dbe7,
0xe9d9074d23372b6bbbadb19fa177381018605d4bdbe59579593d65978919b9af91d7cd412f4f5385cbc5c38d6f0fe1d890886d0b03330951421e0c4880988e6eaabee6ca9492863e260a32222e365a788439573f15315b47a9a79dc18fcfd5a581ab7b7a9eb2e3433bdddcc8a0a4d6ce5e5f1f290161dfd1bfc9c7b3b5d3716717051311202850586c758769547ea2120e9ae0c4b66266c60206304e4563bde79399b7211b1d0d16da6a4a497f76521ae2a6b8c25672aeb04c7c74041408d0d4443a8a96bac0a82a46d2dee4acbccc9c2c64b43c2d27244068708c82739b7d558b83a325351c345ce8,
0xeae4c0ccd8b0685c08072bc5c3e1d705100b3d13099fabb5a91d25675f65738957596d3b514254152d032fadbba36b767f7d78d27eaeba96b4726f63458d99b1b7a70d0e2922140f393f93752141cdbf4f1f190a01041a33c9874ba5817b6c7058204c4e0c1743dddcc8b27a5e74d6a48890189c606612029880ac9e26160624304852534737bebce8e632aa64d0d4b87c97c7b39d8fc1cfd5e3493ecadab61c1b11356171dfd1d3bda19ac4e0e2cec2c6de8a5d69273c1e6e56866a462a5a822e34386285d95b558b9ba09492a284a88c504a3a2844402c368ea683dbe77779e59531cb4d23afb991e9,
0xebcdbbbf67797770686072b42832be37419b555b237d91d7d9e9a3252139a77fb54711352e9ae0a1317eb6dae8bcd0d43a4452565a6a8b1d4fe595cb1c1b27513b43201f198781a52d735389c18f49072f3f033450647884a28a662adec6ca9e8880ac7ab226123e5c586cc0ccd8b04c1614402c1a3375b1ad17095957cfb98296909c9fab7b4b483c18242971610108300c15e7bdc438368e029894a0c8dcdddb45136b5d3d050fe169af5f650b2b0d0e045e74d6a4bace4a4254a88c46d2e60a1e6eaae2a6c2b87c1006ae8692224e76624d85836d6fb79399c5c7b39d97c9c3638dd3d1a9dfe3d5e4ea
]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem tinyOK : batch 8 smallData = true := by decide +kernel
end Sun.Low


namespace Sun.Low.Mid
def q : Subset.Layers := .add 31744440 [36071207586, 116521591428, 29576749197, 237540061360, 63516306980, 50321494402, 68562547911, 258198503607, 32242779243, 83656895337, 35422821550, 65411396019, 89773989525, 26272560033, 24012553221, 11324510775, 93958516960, 82563122835, 57188071575, 36142698636, 36629319744, 59112469872, 40493661453, 96887581635, 8543167296, 28159903260, 50595442128, 371065681476, 50116730400] (.base 193725 811061 [104625, 83670, 109950, 36021, 61000, 47769, 65325, 22587, 54050, 121605, 12884, 10949, 46707, 8469, 10434, 6099, 5494, 122790, 9779, 5530, 8750, 9305, 1380, 38002, 1612])
def bank : List Switch := [⟨11,19,21,23,3321262035000⟩,
⟨72,12,16,8,2656057294800⟩,
⟨27,15,17,7,3490301178000⟩,
⟨24,26,46,74,1143466473240⟩,
⟨59,29,31,25,1936410840000⟩,
⟨36,39,41,71,1516400154360⟩,
⟨18,22,2,20,2073705543000⟩,
⟨82,83,93,61,717011666280⟩,
⟨38,32,34,76,1715786982000⟩,
⟨6,10,14,4,3860282626200⟩,
⟨62,50,58,30,408995364960⟩,
⟨51,54,114,186,347569873560⟩,
⟨53,35,37,5,1482687559080⟩,
⟨199,109,89,91,268843662360⟩,
⟨106,94,104,116,331221486960⟩,
⟨181,171,179,129,193609339560⟩,
⟨150,90,130,86,174403953360⟩,
⟨3,9,13,1,3897899787600⟩,
⟨87,57,63,33,310428878760⟩,
⟨122,78,98,102,175546753200⟩,
⟨79,97,101,119,277763850000⟩,
⟨117,103,107,113,295382014200⟩,
⟨162,118,146,190,43807327200⟩,
⟨67,43,45,65,1206352208880⟩,
⟨137,143,127,73,51172037280⟩,
⟨96,159,216,225,36071207586⟩,
⟨111,85,105,235,116521591428⟩,
⟨123,133,42,167,29576749197⟩,
⟨95,75,81,189,237540061360⟩,
⟨201,207,198,218,63516306980⟩,
⟨144,180,220,172,50321494402⟩,
⟨28,164,140,160,68562547911⟩,
⟨68,84,124,126,258198503607⟩,
⟨92,100,155,145,32242779243⟩,
⟨55,205,40,120,83656895337⟩,
⟨64,183,48,195,35422821550⟩,
⟨70,80,56,232,65411396019⟩,
⟨194,222,66,219,89773989525⟩,
⟨110,210,230,154,26272560033⟩,
⟨44,152,108,142,24012553221⟩,
⟨184,196,168,212,11324510775⟩,
⟨69,231,174,177,93958516960⟩,
⟨206,178,202,227,82563122835⟩,
⟨135,173,121,139,57188071575⟩,
⟨148,156,99,224,36142698636⟩,
⟨47,203,217,49,36629319744⟩,
⟨176,149,166,226,59112469872⟩,
⟨132,60,115,200,40493661453⟩,
⟨112,131,163,125,96887581635⟩,
⟨161,213,147,228,8543167296⟩,
⟨128,138,236,214,28159903260⟩,
⟨175,215,165,185,50595442128⟩,
⟨188,197,187,193,371065681476⟩,
⟨169,209,223,233,50116730400⟩]
def pool : List ℕ := [52,77,88,134,136,141,151,153,157,158,170,182,191,192,204,208,211,221,229,234]
def startPath : P := [(221,221),(211,211),(169,233),(208,208),(184,212),(229,229),(77,77),(157,157),(123,167),(175,185),(199,91),(96,225),(234,234),(206,227),(191,191),(194,219),(117,113),(153,153),(141,141),(51,186),(204,204),(176,226),(192,192),(132,200),(151,151),(201,218),(162,190),(110,154),(182,182),(158,158),(148,224),(112,125),(181,129),(87,33),(111,235),(170,170),(150,86),(122,102),(69,177),(135,139),(161,228),(188,193),(67,65),(95,189),(134,134),(136,136),(144,172),(128,214),(106,116),(82,61),(44,142),(38,76),(64,195),(3,1),(79,119),(137,73),(53,5),(59,25),(70,232),(11,23),(55,120),(88,88),(92,145),(47,49),(28,160),(27,7),(18,20),(52,52),(68,126),(24,74),(62,30),(72,8),(6,4),(36,71)]
def script : List ℕ := (List.flatMap (digits (2^36) 64) [
0x6d03d03a05f03501b08604302107c02200607503b03507e07c01c07805405207004d03a06605202707406f01207d06502207804a03e06505102504702500c06703001e04104002a06a05a04c07705303206b03701806703c03b06805003c01f01d01b07206d06106601400905d05104505a04403b05801c01005c04100904b04103505404f00f04d03e03806804701504702701f04d01901003d03c02a05703b01405004b04600e00600504d04402505202900b05901a01105e03c01904701300905704e02604303901502001b00804904102903800e00302e02001702d02500205603f03e03101100f03b02601801800600503a01601104904204002d02702204603102a04d04101a03803402802e00900804401300604203b027027020010,
0x9703801b09304d03209c06305b09e02500f0bf0270150a60a002408b02401f09e07c02209808a01e0b608603509605903606004303d0b80a408608303e0220b207d01703b02201d07907706c0790590360a40650100ac09b0120aa0920140b009c0250a806e01805a05700e09006502d08908200d06705603508701f00a09d0430110a606502908106c06b0980740540a708905309c09a04a09507503c09e07a02f07a07506207707206307c07b04a08504c01a04d03501004c04900507d06005609001900e09b04d03308c01b01607505501408808606605304301008005702e07b06c06b06105603d07206604908d07e06408c07506f08802900d06c05e05804a02000407907402a04d03903507f07c05606204102707205f04206d06103d] ++ digits (2^36) 55 0xca0c108c0710320180e808907a0d806704c09508b0200e90ba0a009407400e0e004601d0a307b0750c80b608d06303c0300f103901208207e01306102c00506404a0450d70bd05d0de08a0160ee07f0290aa0580250e204503d0d309d05f0b604403b0e80a90150c10c00bf0b207605b0d30a60220e20d60c90e106e03a0c40a10430ac09d0210da06904a0c805c03a0cd0a50430ac02a0070cd0870460b708b02f0930330240b902801c0d20a906f06b0550110d007105906705201d03f0260170b20780380af0a50470790540370b209700108f02900e07203602d0b509a03608203a01608e0220090b506f0080bd0a60530b8032016)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
theorem ok : beginTest 236 105594705216000 13959933310444 q bank pool startPath script = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem cover (n : ℕ) (h : 236 ≤ n) (h' : n ≤ 419) : Good n := by
  have hs : 236 + script.length = 419 := by decide +kernel
  exact begin_spec _ _ _ _ _ _ _ _ ok n h (hs.symm ▸ h')

end Sun.Low.Mid
end

namespace Sun

theorem small' (n : ℕ) (hn : 8 ≤ n) (hn' : n < 420) : Good n := by
  by_cases h : n < 236
  · exact Low.batch_spec _ _ Low.tinyOK n (by omega) hn
      (by rw [show Low.smallData.length = 228 by decide +kernel]; omega)
  · exact Low.Mid.cover n (by omega) (by omega)

end Sun

namespace ReciprocalCut

open OMA.S_mo_316208 OMA.R_mo_316208_R2

def gap (a b : ℕ) : ℤ := (a : ℤ)^2 - (b : ℤ)^2

def gaps (l : List ℕ) : List ℤ := List.zipWith gap l l.tail

def clears (D : ℕ) (l : List ℕ) : Prop :=
  ∀ g ∈ gaps l, g = 0 ∨ g ∣ (D : ℤ)

def scale (l : List ℕ) : ℕ :=
  ((gaps l).toFinset.filter (fun g => g ≠ 0)).lcm Int.natAbs

def cost (D : ℕ) (l : List ℕ) : ℤ :=
  ((gaps l).map (fun g => (D : ℤ)/g)).sum

theorem scale_pos (l : List ℕ) : 0 < scale l := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro g hg
  exact Int.natAbs_ne_zero.mpr (Finset.mem_filter.mp hg).2

theorem clears_iff {D : ℕ} {l : List ℕ} : clears D l ↔ scale l ∣ D := by
  rw [scale, Finset.lcm_dvd_iff]
  constructor
  · intro h g hg
    obtain ⟨hmem,hne⟩ := Finset.mem_filter.mp hg
    have hdiv := (h g (List.mem_toFinset.mp hmem)).resolve_left hne
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
  · intro h g hg
    by_cases h0 : g = 0
    · exact Or.inl h0
    right
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact h g (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg,h0⟩)

theorem path_cost (l : List ℕ) : adjSum l = Sun.cost l := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      change Sun.wt a b + adjSum (b :: ys) = Sun.wt a b + Sun.cost (b :: ys)
      rw [ih]

end ReciprocalCut


end OMA.P_mo_316208_R2_H1

open OMA.S_mo_316208 in
theorem OMA.solution : OMA.R_mo_316208_R2.H1 := by
  intro n h29 h256
  obtain ⟨l, hp, hz⟩ := OMA.P_mo_316208_R2_H1.Sun.small' n (by omega) (by omega)
  have hc : OMA.P_mo_316208_R2_H1.ReciprocalCut.clears
      (OMA.P_mo_316208_R2_H1.ReciprocalCut.scale l) l :=
    OMA.P_mo_316208_R2_H1.ReciprocalCut.clears_iff.mpr dvd_rfl
  have hq := OMA.R_mo_316208_R2.scaled_path (OMA.P_mo_316208_R2_H1.ReciprocalCut.scale l) l hc
  rw [(OMA.P_mo_316208_R2_H1.ReciprocalCut.path_cost l).trans hz, mul_zero] at hq
  refine ⟨OMA.P_mo_316208_R2_H1.ReciprocalCut.scale l, l,
    OMA.P_mo_316208_R2_H1.ReciprocalCut.scale_pos l, hp, hc, ?_⟩
  exact_mod_cast hq
