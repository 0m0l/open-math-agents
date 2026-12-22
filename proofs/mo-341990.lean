import OMAStatements.S_mo_341990
import Mathlib

open OMA.S_mo_341990
namespace KL

def prev (A : IntPoly) : IntPoly
  | 0 => 0
  | n+1 => A n

lemma left (A B : IntPoly) (h : polyDegLe A 1) (n : Nat) :
    polyMul A B n = A 0 * B n + A 1 * prev B n := by
  cases n with
  | zero => simp [polyMul, polyMul.go, prev]
  | succ n =>
    suffices ∀ k, polyMul.go A B (n+1) (k+1) =
        A 0 * B (n+1) + A 1 * B n from this n
    intro k
    induction k with
    | zero => simp [polyMul.go]
    | succ k ih => rw [polyMul.go, ih, h (k+1+1) (by omega), zero_mul, add_zero]

lemma mq (B : IntPoly) (n : Nat) : polyMul polyQ B n = prev B n := by
  rw [left _ _ (by intro i hi; simp [polyQ, show i ≠ 1 by omega])]
  simp [polyQ]

lemma mm (B : IntPoly) (n : Nat) :
    polyMul (polySub polyQ polyOne) B n = prev B n - B n := by
  rw [left _ _ (by intro i hi; simp [polySub, polyQ, polyOne, show i ≠ 1 by omega,
    show i ≠ 0 by omega])]
  simp [polySub, polyQ, polyOne, sub_eq_add_neg, add_comm]

lemma right (A B : IntPoly) (h : polyDegLe B 1) (n : Nat) :
    polyMul A B n = prev A n * B 1 + A n * B 0 := by
  have aux (k : Nat) (hk : k+1 < n) : polyMul.go A B n k = 0 := by
    induction k with
    | zero => rw [polyMul.go, h _ (by omega), mul_zero]
    | succ k ih => rw [polyMul.go, ih (by omega), h _ (by omega), mul_zero, add_zero]
  change polyMul.go A B n n = _
  cases n with
  | zero => simp [polyMul.go, prev]
  | succ n =>
    rw [polyMul.go, Nat.sub_self, prev]
    cases n with
    | zero => rfl
    | succ n => rw [polyMul.go, aux _ (by omega), zero_add, show n+1+1-(n+1)=1 by omega]

lemma oneD (k : Nat) : polyDegLe polyOne k := by
  intro i hi
  simp [polyOne, show i ≠ 0 by omega]

lemma mo (A : IntPoly) : polyMul A polyOne = A := by
  funext n
  rw [right _ _ (oneD _)]
  simp [polyOne]

def delta (n : Nat) : IntPoly := polyRev n polyOne

lemma de (n i : Nat) : delta n i = if i = n then 1 else 0 := by
  simp only [delta, polyRev, polyOne, beq_iff_eq]
  split_ifs <;> omega

lemma shift (n i : Nat) : prev (delta n) i = delta (n+1) i := by
  cases i <;> simp [prev, de]

def r : Nat → IntPoly
  | 0 => polyOne
  | 1 => polySub (delta 1) polyOne
  | n+2 => polySub (polySub (delta (n+2)) (delta (n+1))) (r (n+1))

lemma pair (n i : Nat) :
    r (n+2) i + r (n+1) i = delta (n+2) i - delta (n+1) i := by
  rw [r]
  unfold polySub
  omega

lemma pairP (n i : Nat) :
    prev (r (n+2)) i + prev (r (n+1)) i = delta (n+3) i - delta (n+2) i := by
  rw [← shift (n+2), ← shift (n+1)]
  cases i with
  | zero => rfl
  | succ i => exact pair n i

lemma step (n : Nat) : r (n+3) =
    polyAdd (polyMul polyQ (r (n+1))) (polyMul (polySub polyQ polyOne) (r (n+2))) := by
  funext i
  rw [polyAdd, mq, mm]
  have hp := pairP n i
  have hq := pair (n+1) i
  change r (n+3) i + r (n+2) i = delta (n+3) i - delta (n+2) i at hq
  omega

lemma small (n : Nat) (hn : n ≤ 1) :
    r (n+1) = polyAdd (polyMul polyQ polyZero) (polyMul (polySub polyQ polyOne) (r n)) := by
  have h (i : Nat) : prev polyOne i = delta 1 i := by
    cases i <;> simp [prev, polyOne, de]
  funext i
  rw [polyAdd, mq, mm, show prev polyZero i = 0 by cases i <;> rfl, zero_add]
  interval_cases n
  · rw [r, r, h]; rfl
  · have e : prev (r 1) i = delta 2 i - delta 1 i := by
      rw [← shift 1, ← h i]
      cases i <;> rfl
    rw [e]
    exact sub_eq_of_eq_add (by rw [add_comm]; exact (pair 0 i).symm)

def D {m : Nat} (x w : DihedralElem m) : IntPoly :=
  if x.len < w.len then r (w.len - x.len)
  else if x.side = w.side ∧ x.len = w.len then polyOne else polyZero

lemma eqE {m} {x w : DihedralElem m} (a : x.side = w.side) (b : x.len = w.len) :
    x = w := by cases x; cases w; congr

variable {m : Nat} (hm : 3 ≤ m)

lemma down (x : DihedralElem m) (g : Bool)
    (h : (dihedralMulGen m hm x g).len < x.len) :
    (dihedralMulGen m hm x g).len + 1 = x.len ∧
    (0 < (dihedralMulGen m hm x g).len → (dihedralMulGen m hm x g).side = !g) := by
  unfold dihedralMulGen at *
  split_ifs at * <;> simp_all <;> omega

lemma up (x : DihedralElem m) (g : Bool) (hx : x.len < m)
    (h : ¬ (dihedralMulGen m hm x g).len < x.len) :
    (dihedralMulGen m hm x g).len = x.len + 1 ∧
    (0 < x.len → x.side = !g) ∧
    (x.len + 1 < m → (dihedralMulGen m hm x g).side = g) := by
  unfold dihedralMulGen at *
  split_ifs at * <;> simp_all <;> first | omega | (cases g <;> cases hs : x.side <;> simp_all)

lemma recD (x w : DihedralElem m) (g : Bool) (l : x.len < w.len)
    (h : (dihedralMulGen m hm w g).len < w.len) :
    if (dihedralMulGen m hm x g).len < x.len then
      D x w = D (dihedralMulGen m hm x g) (dihedralMulGen m hm w g)
    else D x w = polyAdd
      (polyMul polyQ (D (dihedralMulGen m hm x g) (dihedralMulGen m hm w g)))
      (polyMul (polySub polyQ polyOne) (D x (dihedralMulGen m hm w g))) := by
  have hw := w.len_le
  obtain ⟨a,b⟩ := down hm w g h
  let y := dihedralMulGen m hm x g
  let z := dihedralMulGen m hm w g
  change z.len + 1 = _ at a
  change 0 < z.len → z.side = _ at b
  rw [D, if_pos l]
  split
  next hx =>
    have c := (down hm x g hx).1
    change y.len + 1 = x.len at c
    change _ = D y z
    rw [D, if_pos (by omega), show w.len - x.len = z.len - y.len by omega]
  next hx =>
    obtain ⟨c,d,e⟩ := up hm x g (by omega) hx
    change y.len = _ at c
    change x.len + 1 < m → y.side = g at e
    have X : D x z = r (z.len - x.len) := by
      unfold D
      split
      · rfl
      next hle =>
        have t : x.len = z.len := by omega
        have s : x.side = z.side := by
          by_cases h0 : x.len = 0
          · rw [x.side_zero h0, z.side_zero (by omega)]
          · rw [d (by omega), b (by omega)]
        rw [if_pos ⟨s,t⟩, t, Nat.sub_self, r]
    rw [X]
    by_cases f : y.len < z.len
    · rw [D, if_pos f]
      let n := z.len - y.len - 1
      rw [show w.len - x.len = n+3 by omega, show z.len - y.len = n+1 by omega,
          show z.len - x.len = n+2 by omega]
      exact step n
    · have Y : D y z = polyZero := by
        rw [D, if_neg f, if_neg]
        rintro ⟨s,t⟩
        rw [e (by omega), b (by omega)] at s
        cases g <;> contradiction
      rw [Y, show w.len - x.len = z.len - x.len + 1 by omega]
      exact small _ (by omega)

lemma total (n : Nat) (f : Nat → IntPoly)
    (hf : ∀ j, j < n → f j = polyAdd (r (j+1)) (r (j+1))) :
    polySub (delta (n+1)) polyOne = polyAdd (polyFinSum n f) (r (n+1)) := by
  induction n with
  | zero =>
    funext i
    change _ = 0 + polySub (delta 1) polyOne i
    simp [polySub]
  | succ n ih =>
    specialize ih (fun j hj => hf j (by omega))
    funext i
    have e := congrFun ih i
    rw [polyFinSum, hf n (by omega)]
    simp only [polyAdd, polySub] at e ⊢
    have hp := pair n i
    change delta (n+2) i - polyOne i = _ + r (n+2) i
    omega

lemma sumD (x w : DihedralElem m) (l : x.len < w.len) :
    polySub (polyRev (w.len - x.len) polyOne) polyOne =
      dihedralIntervalSum m x w (fun z => polyMul (D x z) polyOne) := by
  have hw := w.len_le
  simp only [dihedralIntervalSum, dif_pos l, mo]
  rw [D, if_pos l]
  let n := w.len - x.len - 1
  have t : w.len - x.len = n+1 := by omega
  conv_lhs => rw [t]
  conv_rhs => arg 2; rw [t]
  apply total
  intro j hj
  rw [dif_pos (by omega)]
  simp only [D, show x.len < x.len + 1 + j by omega, if_true,
    show x.len + 1 + j - x.len = j+1 by omega]

def idx (x w : Fin 24) : Nat :=
  (([7707355261671122083665727,
    5818873189450178205586896,
    6751977433915529286693209,
    4757189697128245756133335,
    4833838241281751407162565,
    3765494018180069460687917,
    5819484781848267217138526,
    4833838717211841985849441,
    4752908558034830339052135,
    3440372627536130065777281,
    3760601290943962861612687,
    2537541662307327299319584,
    4833838208700792682556405,
    3765493984453662190881677,
    3760601254110744934224607,
    2537541624714661579614224,
    1945521253221673524108754,
    1701312913161694513624469,
    2864635641438871076732481,
    1885773278977369278882064,
    1880268960837011969715874,
    1634715212686627566357509,
    968692717703393157248519,
    805887218929713635021877] : List Nat)[x.val]! / 11 ^ w.val) % 11

def row : Nat → List Int
  | 0 => [1]
  | 1 => [-1,1]
  | 2 => [1,-2,1]
  | 3 => [-1,2,-2,1]
  | 4 => [-1,3,-3,1]
  | 5 => [1,-3,4,-3,1]
  | 6 => [-1,3,-4,4,-3,1]
  | 7 => [-1,3,-5,5,-3,1]
  | 8 => [1,-3,4,-4,4,-3,1]
  | 9 => []
  | 10 => [1,-4,6,-4,1]
  | _ => []

def R (x w : Fin 24) (i : Nat) : Int := (row (idx x w)).getD i 0

def ex (x w : Fin 24) : Bool :=
  (w == 16 && (x == 0 || x == 2)) ||
  (w == 21 && (x == 0 || x == 1 || x == 6 || x == 7))

def P (x w : Fin 24) := if ex x w then polyAdd polyOne polyQ else polyOne

def swap (x : Fin 24) (k : Fin 3) : Fin 24 :=
  ([[6,7,12,13,18,19,0,1,14,15,20,21,2,3,8,9,22,23,4,5,10,11,16,17],
    [2,4,0,5,1,3,8,10,6,11,7,9,14,16,12,17,13,15,20,22,18,23,19,21],
    [1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22]]
    : List (List (Fin 24)))[k.val]!.getD x.val 0

def term (x w z : Fin 24) : IntPoly :=
  if ex z w then polyAdd (R x z) (prev (R x z)) else R x z

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pal : ∀ x w, s4BruhatLe x w = true → x ≠ w → ∀ i : Fin 8,
    polySub (polyRev (s4Len w - s4Len x) (P x w)) (P x w) i =
    s4IntervalSum x w (term x w) i := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma recS : ∀ x w k, s4BruhatLe x w = true → x ≠ w →
    s4Len (swap w k) < s4Len w → ∀ i : Fin 8,
    R x w i = if s4Len (swap x k) < s4Len x then R (swap x k) (swap w k) i
    else prev (R (swap x k) (swap w k)) i +
      (prev (R x (swap w k)) i - R x (swap w k) i) := by decide +kernel

local instance (x y : Fin 24) (k : Fin 3) : Decidable (s4IsRightMul x y k) := by
  unfold s4IsRightMul
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma uniqueS : ∀ x y k, s4IsRightMul x y k → y = swap x k := by
  decide +kernel

lemma rz (x w : Fin 24) (i : Nat) (hi : 7 ≤ i) : R x w i = 0 := by
  have b : ∀ a b, (row (idx a b)).length ≤ 7 := by decide +kernel
  unfold R
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ((b x w).trans hi)]
  rfl

lemma pD (x w : Fin 24) : polyDegLe (P x w) 1 := by
  intro i hi
  unfold P
  split <;> simp [polyAdd, polyOne, polyQ, show i ≠ 0 by omega, show i ≠ 1 by omega]

lemma prod (x w z : Fin 24) : polyMul (R x z) (P z w) = term x w z := by
  funext n
  rw [right _ _ (pD z w)]
  unfold term P
  split <;> simp [polyAdd, polyOne, polyQ, add_comm]

lemma sumZ (f : Nat → IntPoly) (i : Nat) (h : ∀ k, f k i = 0) (n : Nat) :
    polyFinSum n f i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polyFinSum, polyAdd, ih, h]

lemma tz (x w z : Fin 24) (i : Nat) (hi : 8 ≤ i) : term x w z i = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    unfold term
    split <;> simp [polyAdd, prev, rz x z i (by omega), rz x z (i+1) (by omega)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma facts :
    (∀ x w, s4BruhatLe x w = false → idx x w = 9) ∧
    (∀ w, idx w w = 0 ∧ ex w w = false ∧ s4Len w ≤ 6) ∧
    (∀ x w, s4BruhatLe x w = true → ex x w = true → 3 + s4Len x ≤ s4Len w) ∧
    (∀ x y w, ex y w = true → s4BruhatLe x y = true → ex x w = true) := by
  decide +kernel

end KL

open KL

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_341990.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d A B hd ha hb eq
    funext i
    by_cases h : (d-1)/2 < i
    · rw [ha i h, hb i h]
    have e := congrFun eq i
    simp only [polySub, polyRev, if_pos (show i ≤ d by omega),
      ha (d-i) (by omega), hb (d-i) (by omega)] at e
    omega
  · intro W len ble F lt con diag deg x y w xy yw xw gap
    have le : len x ≤ len y := by
      by_cases h : x = y
      · subst y; exact le_rfl
      exact (lt x y xy h).le
    have aux (z : W) (hz : ble z w) (g : len w - len z ≤ 2) : F z w = polyOne := by
      have b : polyDegLe (F z w) 0 := by
        by_cases e : z = w
        · exact diag z w hz e
        simpa [show (len w - len z - 1)/2 = 0 by omega] using deg z w hz e
      funext i
      cases i with
      | zero => exact con z w hz
      | succ i => exact b _ (by omega)
    rw [aux x xw gap, aux y yw (by omega)]
    exact ⟨rfl, rfl, fun _ => le_rfl⟩
  · intro m hm
    refine ⟨D, fun _ _ => polyOne, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · intro x w hn
      rw [D, if_neg (fun h => hn (.inr h)), if_neg]
      exact fun h => hn (.inl (eqE h.1 h.2))
    · intro w
      simp [D]
    · intro x w g h ne
      exact recD hm x w g (h.resolve_left ne)
    · intro x w h ne
      exact ⟨oneD _, sumD x w (h.resolve_left ne)⟩
    · intro x w _
      exact ⟨rfl, fun i => by simp only [polyOne]; split <;> decide⟩
    · exact fun _ _ _ _ _ _ => le_rfl
  · obtain ⟨h0,hd,hg,hm⟩ := facts
    refine ⟨R, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · intro x w h
      funext i
      rw [R, h0 x w h]
      cases i <;> rfl
    · intro w
      funext i
      rw [R, (hd w).1]
      cases i <;> rfl
    · intro x w k xs ws h ne a b l
      rw [uniqueS x xs k a] at *
      rw [uniqueS w ws k b] at *
      have e (i : Nat) :
          R x w i = if s4Len (swap x k) < s4Len x then R (swap x k) (swap w k) i
          else prev (R (swap x k) (swap w k)) i +
            (prev (R x (swap w k)) i - R x (swap w k) i) := by
        by_cases hi : i < 8
        · exact recS x w k h ne l ⟨i,hi⟩
        cases i with
        | zero => omega
        | succ i =>
          simp only [prev, rz _ _ i (by omega), rz _ _ (i+1) (by omega)]
          split <;> rfl
      split
      next hlt => exact funext fun i => (e i).trans (if_pos hlt)
      next hn =>
        funext i
        rw [polyAdd, mq, mm, e, if_neg hn]
    · intro w
      simp [P, (hd w).2.1]
    · intro x w h ne
      constructor
      · by_cases he : ex x w = true
        · have g := hg x w h he
          exact fun i hi => pD x w i (by omega)
        · simp only [P, if_neg he]
          exact oneD _
      · simp only [prod]
        funext i
        by_cases hi : i < 8
        · exact pal x w h ne ⟨i,hi⟩
        have b := (hd w).2.2
        rw [polySub, polyRev, if_neg (by omega), pD x w i (by omega), sub_zero]
        symm
        unfold s4IntervalSum
        apply sumZ
        intro j
        split
        · dsimp only
          split
          · exact tz _ _ _ _ (by omega)
          · rfl
        · rfl
    · intro x w _ i
      unfold P
      split <;> simp only [polyAdd, polyOne, polyQ] <;> split_ifs <;> omega
    · intro x y w xy _ i
      by_cases e : ex y w = true
      · simp [P, e, hm x y w e xy]
      simp only [P, if_neg e]
      split
      · unfold polyAdd polyQ
        split <;> omega
      · exact le_rfl
