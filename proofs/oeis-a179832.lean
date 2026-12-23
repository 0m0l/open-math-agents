import OMAStatements.S_oeis_a179832

namespace Src.S_oeis_a179832

def dyckPair (left right : List Bool) : List Bool :=
  true :: (left ++ (false :: right))

def splitAtClose : List Bool → ℕ → List Bool × List Bool
  | [], _ => ([], [])
  | true :: w, depth =>
      let (inside, after) := splitAtClose w (depth + 1)
      (true :: inside, after)
  | false :: w, 0 => ([], w)
  | false :: w, depth + 1 =>
      let (inside, after) := splitAtClose w depth
      (false :: inside, after)

def forkTransform : ℕ → List Bool → List Bool
  | 0, w => w
  | _ + 1, [] => []
  | k + 1, _ :: w =>
      let (left, right) := splitAtClose w 0
      match left with
      | [] => dyckPair (forkTransform k right) []
      | _ :: leftTail =>
          let (x, y) := splitAtClose leftTail 0
          let newRight := forkTransform k (dyckPair y right)
          match x with
          | [] => dyckPair [] newRight
          | _ :: _ => dyckPair newRight (forkTransform k x)

def dyckIterate : ℕ → List Bool
  | 0 => [true, true, false, false, true, false]
  | k + 1 =>
      let w := dyckIterate k
      dyckPair (forkTransform w.length w) []

def a179757Row (r : ℕ) : List Bool :=
  true :: (dyckIterate (r + 1)).drop 3

def A179831 (n : ℕ) : ℕ :=
  let r := 4 * n
  if ((a179757Row r)[r]?).getD false then 1 else 0

def Claim : Prop := ∀ n : ℕ, 165 ≤ n → A179831 n = 1 

end Src.S_oeis_a179832


open Src.S_oeis_a179832

inductive BT where
  | E : BT
  | N : BT → BT → BT
deriving DecidableEq

namespace BT

def size : BT → ℕ
  | E => 0
  | N l r => 1 + size l + size r

def T : BT → BT
  | E => E
  | N E r => N (T r) E
  | N (N x y) r =>
      match x with
      | E => N E (T (N y r))
      | N a b => N (T (N y r)) (T (N a b))
  termination_by t => size t
  decreasing_by
    all_goals simp [size] at *
    all_goals omega

end BT

namespace BT

theorem size_T (t : BT) : size (T t) = size t := by
  induction t using T.induct with
  | case1 => simp [T, size]
  | case2 r ih => simp [T, size, ih]
  | case3 y r ih => simp [T, size, ih]; omega
  | case4 a b y r ih1 ih2 => simp [T, size, ih1, ih2]; omega

end BT

namespace BT

def word : BT → List Bool
  | E => []
  | N l r => true :: (word l ++ false :: word r)

@[simp] theorem word_E : word E = [] := rfl
@[simp] theorem word_N (l r : BT) : word (N l r) = true :: (word l ++ false :: word r) := rfl

theorem word_eq_nil (t : BT) : word t = [] ↔ t = E := by
  cases t <;> simp

theorem length_word (t : BT) : (word t).length = 2 * size t := by
  induction t with
  | E => rfl
  | N l r ihl ihr => simp [word, size, ihl, ihr]; omega

theorem split_general (l : BT) (w : List Bool) (d : ℕ) :
    splitAtClose (word l ++ false :: w) d =
      match d with
      | 0 => (word l, w)
      | e + 1 =>
          let p := splitAtClose w e
          (word l ++ false :: p.1, p.2) := by
  induction l generalizing w d with
  | E =>
      cases d with
      | zero => simp [splitAtClose]
      | succ e => simp [splitAtClose]
  | N a b iha ihb =>
      -- word (N a b) ++ false :: w = true :: (word a ++ false :: (word b ++ false :: w))
      have hword : word (N a b) ++ false :: w = true :: (word a ++ false :: (word b ++ false :: w)) := by
        simp [word, List.append_assoc]
      cases d with
      | zero =>
          -- splitAtClose (true :: ...) 0
          rw [hword]
          simp only [splitAtClose]
          -- recurse at depth 1
          have := iha (word b ++ false :: w) 1
          -- iha at depth 1 = e+1 with e=0
          simp only [Nat.add_eq, Nat.reduceAdd] at this
          -- this : splitAtClose ... 1 = let p := splitAtClose (word b ++ false::w) 0 in ...
          -- use ihb at depth 0
          have hb := ihb w 0
          simp only at hb
          -- combine
          simp [this, hb, word]
      | succ e =>
          rw [hword]
          simp only [splitAtClose]
          have ha := iha (word b ++ false :: w) (e + 2)
          -- depth e+2 = (e+1)+1
          have hb := ihb w (e + 1)
          simp [ha, hb, word, List.append_assoc]

end BT

namespace BT

theorem split_word (l r : BT) :
    splitAtClose (word l ++ false :: word r) 0 = (word l, word r) := by
  simpa using split_general l (word r) 0

end BT

namespace BT

theorem fork_eq_T (f : ℕ) (t : BT) (h : size t ≤ f) :
    forkTransform f (word t) = word (T t) := by
  induction f generalizing t with
  | zero =>
      have : t = E := by
        cases t with
        | E => rfl
        | N l r => simp [size] at h
      subst this
      simp [forkTransform, T]
  | succ f ih =>
      cases t with
      | E => simp [forkTransform, T]
      | N l r =>
          -- word (N l r) = true :: ...
          cases l with
          | E =>
              have hr : size r ≤ f := by
                simp [size] at h; omega
              have hsplit := split_word E r
              simp only [word_E, List.nil_append] at hsplit
              simp [forkTransform, splitAtClose, word_E, word_N, hsplit, T, ih r hr, dyckPair]
          | N x y =>
              -- left nonempty
              have hsize : size (N y r) ≤ f := by
                simp [size] at h ⊢; omega
              have hxsize : size x ≤ f := by
                simp [size] at h ⊢; omega
              have hsplit1 := split_word (N x y) r
              have hsplit2 := split_word x y
              have hsplit3 := split_word y r
              have hwordxy : word (N x y) = true :: (word x ++ false :: word y) := rfl
              -- dyckPair y r = word (N y r)
              have hdyck : dyckPair (word y) (word r) = word (N y r) := rfl
              simp [word_N, word_E, List.append_assoc] at hsplit1 hsplit2 hwordxy hdyck
              cases x with
              | E =>
                  simp [word_E, word_N, List.append_assoc] at hsplit1 hsplit2
                  rw [word_N]
                  simp [forkTransform, word_E, word_N, hsplit1, hsplit3, hsplit2, T, hdyck, dyckPair]
                  exact ih (N y r) hsize
              | N a b =>
                  have hxsize' : size (N a b) ≤ f := by
                    simp [size] at h ⊢; omega
                  simp [word_N, List.append_assoc] at hsplit1 hsplit2
                  rw [word_N]
                  simp [forkTransform, word_N, hsplit1, hsplit3, hsplit2, T, hdyck, dyckPair]
                  rw [show true :: (y.word ++ false :: r.word) = word (N y r) from rfl,
                      show true :: (a.word ++ false :: b.word) = word (N a b) from rfl]
                  rw [ih (N y r) hsize, ih (N a b) hxsize']

end BT

namespace BT

def seed : BT := N (N E E) (N E E)

def I : ℕ → BT
  | 0 => seed
  | k + 1 => N (T (I k)) E

theorem size_I (k : ℕ) : size (I k) = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [I, size, size_T, ih]; omega

theorem dyckIterate_eq (k : ℕ) : dyckIterate k = word (I k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hsize : size (I k) ≤ (word (I k)).length := by
        rw [length_word]; omega
      have hf := fork_eq_T (word (I k)).length (I k) hsize
      have hlen : (dyckIterate k).length = (word (I k)).length := by rw [ih]
      simp [dyckIterate, I, ih, hlen, hf, dyckPair]

end BT

namespace BT

def leaf : BT := N E E

def tmpl : ℕ → BT → BT → BT
  | 0, H, S =>
      (N (N E (N (N E (N (N E E) (N (N (N H E) (N E E)) (N E E)))) (N (N E (N (N (N E (N (N E E) E)) S) E)) E))) E)
  | 1, H, S =>
      (N (N E (N (N (N E E) (N (N H (N (N E (N E E)) E)) E)) (N (N E (N (N (N E (N (N E E) E)) S) E)) E))) E)
  | 2, H, S =>
      (N (N E (N (N (N E E) (N (N H (N (N E (N E E)) E)) E)) (N E (N (N (N (N E E) (N (N E E) E)) S) E)))) E)
  | 3, H, S =>
      (N (N E (N (N E (N (N E E) (N (N (N H E) (N E E)) (N E E)))) (N E (N (N (N (N E E) (N (N E E) E)) S) E)))) E)
  | _, _, _ => E

end BT


namespace BT

theorem step1 (a b S : BT) :
    N (T (tmpl 1 (N a b) S)) E = tmpl 2 (T (N S E)) (T (N a b)) := by
  simp [tmpl, T]

theorem step2 (a b S : BT) :
    N (T (tmpl 2 (N a b) S)) E = tmpl 3 (T S) (T (N a b)) := by
  simp [tmpl, T]

theorem step3 (H S : BT) :
    N (T (tmpl 3 H S)) E = tmpl 0 (T S) (T (N H E)) := by
  simp [tmpl, T]

theorem step0 (H S : BT) :
    N (T (tmpl 0 H S)) E = tmpl 1 (T (N S E)) (T (N H E)) := by
  simp [tmpl, T]

end BT

namespace BT

theorem size_eq_zero (t : BT) : size t = 0 ↔ t = E := by
  cases t <;> simp [size]

theorem tmpl_size (r : ℕ) (H S : BT) (hr : r < 4) :
    size (tmpl r H S) = (match r with | 0 => 18 | 1 => 17 | 2 => 17 | 3 => 18 | _ => 0) + size H + size S := by
  interval_cases r <;> simp [tmpl, size] <;> omega

end BT

namespace BT

theorem size_pos (t : BT) (h : t ≠ E) : 0 < size t := by
  cases t with
  | E => exact absurd rfl h
  | N l r => simp [size]

theorem T_ne_E (t : BT) (h : t ≠ E) : T t ≠ E := by
  intro heq
  have := size_pos t h
  rw [← size_T t, heq] at this
  simp [size] at this

theorem N_ne_E (l r : BT) : N l r ≠ E := by simp

end BT

namespace BT

def rel : ℕ → BT → BT → Prop
  | 0, H, S => size S = size H + 1
  | 1, H, S => size H = size S + 1
  | 2, H, S => size H = size S
  | 3, H, S => size H = size S
  | _, _, _ => True

def Inv (r : ℕ) (t : BT) : Prop :=
  ∃ H S, H ≠ E ∧ S ≠ E ∧ rel r H S ∧ t = tmpl r H S

theorem inv_step0 (t : BT) (h : Inv 0 t) : Inv 1 (N (T t) E) := by
  obtain ⟨H, S, hH, hS, hrel, rfl⟩ := h
  refine ⟨T (N S E), T (N H E), T_ne_E _ (N_ne_E _ _), T_ne_E _ (N_ne_E _ _), ?_, step0 H S⟩
  · simp [rel, size_T, size] at hrel ⊢
    omega

theorem inv_step1 (t : BT) (h : Inv 1 t) : Inv 2 (N (T t) E) := by
  obtain ⟨H, S, hH, hS, hrel, rfl⟩ := h
  cases H with
  | E => exact absurd rfl hH
  | N a b =>
      refine ⟨T (N S E), T (N a b), T_ne_E _ (N_ne_E _ _), T_ne_E _ (N_ne_E _ _), ?_, step1 a b S⟩
      · simp [rel, size_T, size] at hrel ⊢
        omega

theorem inv_step2 (t : BT) (h : Inv 2 t) : Inv 3 (N (T t) E) := by
  obtain ⟨H, S, hH, hS, hrel, rfl⟩ := h
  cases H with
  | E => exact absurd rfl hH
  | N a b =>
      refine ⟨T S, T (N a b), ?_, T_ne_E _ (N_ne_E _ _), ?_, step2 a b S⟩
      · exact T_ne_E _ hS
      · simp [rel, size_T] at hrel ⊢
        exact hrel.symm

theorem inv_step3 (t : BT) (h : Inv 3 t) : Inv 0 (N (T t) E) := by
  obtain ⟨H, S, hH, hS, hrel, rfl⟩ := h
  refine ⟨T S, T (N H E), T_ne_E _ hS, T_ne_E _ (N_ne_E _ _), ?_, step3 H S⟩
  · simp [rel, size_T, size] at hrel ⊢
    omega

end BT


namespace BT

def Tf : ℕ → BT → BT
  | 0, t => t
  | _ + 1, E => E
  | f + 1, N E r => N (Tf f r) E
  | f + 1, N (N E y) r => N E (Tf f (N y r))
  | f + 1, N (N (N a b) y) r => N (Tf f (N y r)) (Tf f (N a b))

theorem Tf_eq_T (f : ℕ) (t : BT) (h : size t ≤ f) : Tf f t = T t := by
  induction f generalizing t with
  | zero =>
      cases t with
      | E => simp [Tf, T]
      | N l r => simp [size] at h
  | succ f ih =>
      cases t with
      | E => simp [Tf, T]
      | N l r =>
          cases l with
          | E =>
              have hr : size r ≤ f := by simp [size] at h; omega
              simp [Tf, T, ih r hr]
          | N x y =>
              have hy : size (N y r) ≤ f := by simp [size] at h ⊢; omega
              cases x with
              | E => simp [Tf, T, ih (N y r) hy]
              | N a b =>
                  have hx : size (N a b) ≤ f := by simp [size] at h ⊢; omega
                  simp [Tf, T, ih (N y r) hy, ih (N a b) hx]

def Iexec : ℕ → BT
  | 0 => seed
  | k + 1 =>
      let t := Iexec k
      N (Tf (k + 3) t) E

theorem Iexec_eq (k : ℕ) : Iexec k = I k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hsize : size (I k) ≤ k + 3 := by rw [size_I]
      simp [Iexec, I, ih, Tf_eq_T (k + 3) (I k) hsize]

end BT

namespace BT

def getAt : BT → List Bool → BT
  | t, [] => t
  | E, _ => E
  | N l _, false :: p => getAt l p
  | N _ r, true :: p => getAt r p

def qH1 : List Bool := [false,true,false,true,false,false]
def qS1 : List Bool := [false,true,true,false,true,false,true]

def baseCheck (t : BT) : Bool :=
  let H := getAt t qH1
  let S := getAt t qS1
  decide (H ≠ E) && decide (S ≠ E) && decide (size H = size S + 1) && decide (t = tmpl 1 H S)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem baseCheck_661 : baseCheck (Iexec 661) = true := by
  decide

theorem base661exec : Inv 1 (Iexec 661) := by
  have h := baseCheck_661
  simp [baseCheck] at h
  obtain ⟨⟨⟨hH, hS⟩, hrel⟩, heq⟩ := h
  exact ⟨getAt (Iexec 661) qH1, getAt (Iexec 661) qS1, hH, hS, hrel, heq⟩

end BT

namespace BT

theorem base661 : Inv 1 (I 661) := by
  rw [← Iexec_eq]
  exact base661exec

theorem inv_I (k : ℕ) (h : 661 ≤ k) : Inv (k % 4) (I k) := by
  induction k, h using Nat.le_induction with
  | base =>
      simpa using base661
  | succ k hle ih =>
      have hlt : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hI : I (k + 1) = N (T (I k)) E := rfl
      interval_cases hk : k % 4
      · have hmod : (k + 1) % 4 = 1 := by simp [Nat.add_mod, hk]
        rw [hmod, hI]
        exact inv_step0 _ (by simpa [hk] using ih)
      · have hmod : (k + 1) % 4 = 2 := by simp [Nat.add_mod, hk]
        rw [hmod, hI]
        exact inv_step1 _ (by simpa [hk] using ih)
      · have hmod : (k + 1) % 4 = 3 := by simp [Nat.add_mod, hk]
        rw [hmod, hI]
        exact inv_step2 _ (by simpa [hk] using ih)
      · have hmod : (k + 1) % 4 = 0 := by simp [Nat.add_mod, hk]
        rw [hmod, hI]
        exact inv_step3 _ (by simpa [hk] using ih)

end BT

namespace BT

theorem target_bit (H S : BT) (hrel : size H = size S + 1) :
    (word (tmpl 1 H S))[size (tmpl 1 H S) - 2]? = some true := by
  let pre : List Bool := [true,true,false,true,true,true,false,false,true,true] ++ word H ++ [false,true,true,false]
  let suf : List Bool := [false,false,false,true,true,false,true,true,true,false,true,true,false,false,false] ++ word S ++ [false,false,false]
  have hword : word (tmpl 1 H S) = pre ++ [true,false] ++ suf := by
    simp [tmpl, word, pre, suf, List.append_assoc]
  have hpre : pre.length = 14 + 2 * size H := by
    simp [pre, length_word]
    omega
  have hsize : size (tmpl 1 H S) = 17 + size H + size S := by
    simpa using tmpl_size 1 H S (by norm_num)
  have hidx : size (tmpl 1 H S) - 2 = pre.length := by
    omega
  have hget : ((pre ++ [true,false]) ++ suf)[pre.length]? = some true := by
    rw [List.getElem?_append_left (by simp)]
    rw [List.getElem?_append_right (le_refl _)]
    simp
  rw [hword, hidx]
  exact hget

end BT

theorem row_index (r : ℕ) (hr : 0 < r) :
    (a179757Row r)[r]? = (dyckIterate (r + 1))[r + 2]? := by
  cases r with
  | zero => exact absurd hr (lt_irrefl _)
  | succ m =>
      have hidx : 3 + m = m + 1 + 2 := by omega
      simp [a179757Row, hidx]

theorem Task.claim_holds : Src.S_oeis_a179832.Claim := by
  intro n hn
  have hk661 : 661 ≤ 4 * n + 1 := by omega
  have hmod : (4 * n + 1) % 4 = 1 := by omega
  have hinv := BT.inv_I (4 * n + 1) hk661
  rw [hmod] at hinv
  obtain ⟨H, S, hH, hS, hrel, ht⟩ := hinv
  have hbit := BT.target_bit H S hrel
  have hiter := BT.dyckIterate_eq (4 * n + 1)
  have hsize := BT.size_I (4 * n + 1)
  have hidx : 4 * n + 1 + 1 = BT.size (BT.tmpl 1 H S) - 2 := by
    rw [← ht]
    omega
  have hget : (dyckIterate (4 * n + 1))[4 * n + 1 + 1]? = some true := by
    rw [hiter, ht, hidx]
    exact hbit
  have hrow := row_index (4 * n) (by omega)
  have hget2 : (dyckIterate (4 * n + 1))[4 * n + 2]? = some true := hget
  have hrow2 : (a179757Row (4 * n))[4 * n]? = some true := by
    rw [hrow]
    exact hget2
  simp [A179831, hrow2]

namespace Src.S_oeis_a179832.Bridge

open OMA.S_oeis_a179832

def toBT : SExp → BT
  | .nil => BT.E
  | .cons a b => BT.N (toBT a) (toBT b)

theorem toBT_a082358 (s : SExp) : toBT (a082358 s) = BT.T (toBT s) := by
  induction s using a082358.induct with
  | case1 => simp [a082358, BT.T, toBT]
  | case2 x y b c ih1 ih2 =>
      rw [a082358]
      simp only [toBT] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp [BT.T]
  | case3 b c ih1 ih2 =>
      rw [a082358]
      simp only [toBT] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp [BT.T]
  | case4 b ih1 ih2 =>
      rw [a082358]
      simp only [toBT] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp [BT.T]

def bnat (b : Bool) : ℕ := if b then 1 else 0

theorem bits_eq (s : SExp) : s.bits = (BT.word (toBT s)).map bnat := by
  induction s with
  | nil => rfl
  | cons a b iha ihb => simp [SExp.bits, toBT, BT.word, iha, ihb, bnat]

theorem bits_lt (s : SExp) : ∀ l ∈ s.bits, l < 2 := by
  intro l hl
  rw [bits_eq] at hl
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
  cases b <;> simp [bnat]

theorem length_bits (s : SExp) : s.bits.length = 2 * BT.size (toBT s) := by
  rw [bits_eq, List.length_map, BT.length_word]

theorem tree_rel (k : ℕ) :
    ∃ X, BT.I (k + 1) = BT.N (BT.N BT.E X) BT.E ∧ toBT (a179756Tree (k + 1)) = BT.N X BT.E := by
  induction k with
  | zero =>
      refine ⟨BT.N (BT.N BT.E BT.E) BT.E, ?_, rfl⟩
      simp [BT.I, BT.seed, BT.T]
  | succ k ih =>
      obtain ⟨X, hI, hT⟩ := ih
      refine ⟨BT.T (BT.N X BT.E), ?_, ?_⟩
      · show BT.N (BT.T (BT.I (k + 1))) BT.E = _
        rw [hI]
        simp [BT.T]
      · have h : a179756Tree (k + 1 + 1) = a122237 (a179756Tree (k + 1)) := by
          simp only [a179756Tree, Nat.add_sub_cancel]
          rw [Function.iterate_succ_apply']
        rw [h]
        simp only [a122237, a057548, toBT, toBT_a082358, hT]

theorem row_eq (n : ℕ) : a179757Row n = BT.word (toBT (a179756Tree (n + 1))) := by
  obtain ⟨X, hI, hT⟩ := tree_rel n
  rw [hT, a179757Row, BT.dyckIterate_eq, hI]
  simp

theorem size_tree (n : ℕ) : BT.size (toBT (a179756Tree (n + 1))) = n + 3 := by
  obtain ⟨X, hI, hT⟩ := tree_rel n
  have h := BT.size_I (n + 1)
  rw [hI] at h
  rw [hT]
  simp [BT.size] at h ⊢
  omega

def rowL (n : ℕ) : List ℕ := (Nat.digits 2 (a179757 n)).reverse

theorem rowL_eq (n : ℕ) : rowL (n + 1) = (a179756Tree (n + 1)).bits := by
  obtain ⟨X, hI, hT⟩ := tree_rel n
  have hb : (a179756Tree (n + 1)).bits = 1 :: (BT.word X ++ [false]).map bnat := by
    rw [bits_eq, hT]
    simp [bnat]
  unfold rowL a179757 SExp.toNat
  rw [Nat.digits_ofDigits 2 (by norm_num)]
  · simp
  · intro l hl
    exact bits_lt _ l (List.mem_reverse.1 hl)
  · intro hne
    rw [List.getLast_reverse]
    simp [hb]

theorem length_rowL (n : ℕ) : (rowL (n + 1)).length = 2 * n + 6 := by
  rw [rowL_eq, length_bits, size_tree]
  ring

theorem prefix_len (j : ℕ) : ((List.range' 1 j).flatMap rowL).length = j * j + 5 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [List.range'_1_concat, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show 1 + j = j + 1 by omega, length_rowL]
      ring

theorem a179763_at (j : ℕ) : a179763 (j * j + 6 * j + 1) = (rowL (j + 1)).getD j 0 := by
  unfold a179763
  have hr : List.range' 1 (j * j + 6 * j + 1) = List.range' 1 j ++ ((j + 1) :: List.range' (j + 2) (j * j + 5 * j)) := by
    rw [show j * j + 6 * j + 1 = j + ((j * j + 5 * j) + 1) by ring, ← List.range'_append_1,
      List.range'_succ, show 1 + j = j + 1 by omega]
  have hf : (List.range' 1 (j * j + 6 * j + 1)).flatMap (fun n => (Nat.digits 2 (a179757 n)).reverse)
      = (List.range' 1 (j * j + 6 * j + 1)).flatMap rowL := rfl
  rw [hf, hr, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [prefix_len]; omega), prefix_len,
    List.getElem?_append_left (by rw [length_rowL]; omega)]
  congr 2
  omega

theorem a179831_eq (m : ℕ) : a179831 m = bnat (((a179757Row (4 * m))[4 * m]?).getD false) := by
  have hidx : (4 * m + 1 + 2) ^ 2 - 8 = (4 * m) * (4 * m) + 6 * (4 * m) + 1 := by
    have : (4 * m + 1 + 2) ^ 2 = (4 * m) * (4 * m) + 6 * (4 * m) + 9 := by ring
    omega
  unfold a179831 a179830
  rw [hidx, a179763_at, rowL_eq, bits_eq, ← row_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (a179757Row (4 * m))[4 * m]? <;> simp [bnat]

end Src.S_oeis_a179832.Bridge

theorem OMA.solution : type_of% @OMA.S_oeis_a179832.main := by
  intro m hm
  refine ⟨by omega, ?_⟩
  have h := Task.claim_holds m hm
  unfold Src.S_oeis_a179832.A179831 at h
  dsimp only at h
  rw [Src.S_oeis_a179832.Bridge.a179831_eq]
  split_ifs at h with hb
  · rw [hb]
    rfl
