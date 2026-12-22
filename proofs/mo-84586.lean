import OMAStatements.S_mo_84586
import Mathlib

namespace OMA.S_mo_84586.Helper


abbrev V := Fin 24 → ℤ
abbrev C := Fin 4 → Bool
abbrev D := Fin 4 → ℤ
abbrev F := Fin 6 → Bool
def parity (f : F) := ((f 0 ^^ f 1) ^^ (f 2 ^^ f 3)) ^^ (f 4 ^^ f 5)
def four {α : Type} (a b c d : α) (i : Fin 4) :=
  match i.val with | 0 => a | 1 => b | 2 => c | _ => d

lemma rep (c : C) : c = four (c 0) (c 1) (c 2) (c 3) := by
  funext i; fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
lemma hex_prop (h : Fin 6 → Fin 4) (hh : inHexacode h) :
    hexWeight h % 2 = 0 ∧ (h ≠ (fun _ => 0) → 4 ≤ hexWeight h) := by
  obtain ⟨a,b,c,e⟩ := hh
  rw [funext e]
  have z : ∀ a b c, hexWeight (hexacodeWord a b c) % 2 = 0 ∧
      (4 ≤ hexWeight (hexacodeWord a b c) ∨ (a = 0 ∧ b = 0 ∧ c = 0)) := by decide
  refine ⟨(z a b c).1, fun hne => (z a b c).2.resolve_right ?_⟩
  rintro ⟨rfl,rfl,rfl⟩; apply hne; funext j; revert j; decide

lemma hex_add (a b c d e f : Fin 4) (j : Fin 6) :
    gf4Add (hexacodeWord a b c j) (hexacodeWord d e f j) =
      hexacodeWord (gf4Add a d) (gf4Add b e) (gf4Add c f) j := by
  have : Std.Commutative gf4Add := ⟨by decide⟩
  have : Std.Associative gf4Add := ⟨by decide⟩
  have mul : ∀ a b c, gf4Mul (gf4Add a b) c = gf4Add (gf4Mul a c) (gf4Mul b c) := by decide
  simp only [hexacodeWord, mul]
  ac_rfl

lemma gz : inGolay (fun _ => false) := by refine ⟨false, ?_, ?_, 0, 0, 0, ?_⟩ <;> decide
lemma go : inGolay (fun _ => true) := by refine ⟨false, ?_, ?_, 0, 0, 0, ?_⟩ <;> decide

set_option maxHeartbeats 2000000 in
lemma cx (u v : C) :
    colParity (fun r => u r ^^ v r) = (colParity u ^^ colParity v) ∧
    colProj (fun r => u r ^^ v r) = gf4Add (colProj u) (colProj v) := by
  rw [rep u, rep v]
  generalize u 0 = a, u 1 = b, u 2 = c, u 3 = d, v 0 = e, v 1 = f, v 2 = g, v 3 = h
  revert a b c d e f g h; decide

lemma gx (u v : Fin 24 → Bool) (hu : inGolay u) (hv : inGolay v) :
    inGolay (fun i => u i ^^ v i) := by
  rcases hu with ⟨p,h,t,a,b,c,k⟩
  rcases hv with ⟨q,l,s,d,e,f,w⟩
  refine ⟨p ^^ q, ?_, ?_, gf4Add a d, gf4Add b e, gf4Add c f, ?_⟩
  · intro j; exact (cx (extractCol u j) (extractCol v j)).1.trans (by rw [h,l])
  · rw [← t, ← s]; simp only [extractCol]; have : Std.Commutative Bool.xor := ⟨by decide⟩; ac_rfl
  · intro j; dsimp only at k w; exact (cx (extractCol u j) (extractCol v j)).2.trans (by rw [k,w,hex_add])

set_option maxHeartbeats 2000000 in
lemma mog (c : C) (p : Bool) (s : Fin 4) (t : Bool) :
    (colParity c = p ∧ colProj c = s ∧ c 0 = t) ↔ c = mogCol p s t := by
  rw [funext_iff, rep c]
  generalize c 0 = a, c 1 = b, c 2 = d, c 3 = e
  revert a b d e p s t; decide

def bit (t : Bool) : ℕ := if t then 1 else 0
def nz (s : Fin 4) : ℕ := if s = 0 then 0 else 1
def count (u : F) := bit (u 0) + bit (u 1) + bit (u 2) + bit (u 3) + bit (u 4) + bit (u 5)
lemma count_par (u : F) : count u % 2 = bit (parity u) := by
  unfold count parity
  generalize u 0 = a, u 1 = b, u 2 = c, u 3 = d, u 4 = e, u 5 = f
  revert a b c d e f; decide

lemma idx (i : Fin 24) : mogIdx ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩ = i := by
  apply Fin.ext; simp only [mogIdx]; omega

set_option maxHeartbeats 2000000 in
lemma gp (w : Fin 24 → Bool) (hw : inGolay w) :
    golayWeight w % 4 = 0 ∧ (w ≠ (fun _ => false) → 8 ≤ golayWeight w) := by
  rcases hw with ⟨p,h,t,a,b,c,k⟩
  let u := fun j => extractCol w j 0
  let y := hexacodeWord a b c
  have hc (j) : extractCol w j = mogCol p (y j) (u j) :=
    (mog _ _ _ _).mp ⟨h j,k j,rfl⟩
  have e := count_par u
  change parity u = p at t
  rw [t] at e
  have ⟨he,hm⟩ := hex_prop y ⟨a,b,c,fun _ => rfl⟩
  change (nz (y 0) + nz (y 1) + nz (y 2) + nz (y 3) + nz (y 4) + nz (y 5)) % 2 = 0 at he
  unfold golayWeight
  simp only [hc]
  cases p
  · have cw : ∀ s t, colWeight (mogCol false s t) =
        2 * nz s + 4 * (if s = 0 then bit t else 0) := by decide
    simp only [cw]
    constructor
    · omega
    intro hn
    by_cases hz : y = fun _ => 0
    · have hp : count u ≠ 0 := by
        intro h0; apply hn; funext i
        have hu (j : Fin 6) : u j = false := by
          have h1 : bit (u j) = 0 := by
            unfold count at h0; fin_cases j <;> simp only [Fin.reduceFinMk] <;> omega
          cases hj : u j <;> first | rfl | simp [hj,bit] at h1
        rw [← idx i]
        change extractCol w _ _ = false
        rw [hc,hz,hu]
        exact (show ∀ r, mogCol false 0 false r = false by decide) _
      change count u % 2 = 0 at e
      simp only [hz, if_true]
      unfold count at hp e; omega
    · specialize hm hz
      change 4 ≤ nz (y 0) + nz (y 1) + nz (y 2) + nz (y 3) + nz (y 4) + nz (y 5) at hm
      omega
  · have cw : ∀ s t, 1 ≤ colWeight (mogCol true s t) ∧
        colWeight (mogCol true s t) + 2 * nz s + 2 * bit t =
          3 + 4 * (if s ≠ 0 then bit t else 0) := by decide
    have l0 := cw (y 0) (u 0)
    have l1 := cw (y 1) (u 1)
    have l2 := cw (y 2) (u 2)
    have l3 := cw (y 3) (u 3)
    have l4 := cw (y 4) (u 4)
    have l5 := cw (y 5) (u 5)
    change count u % 2 = 1 at e
    unfold count at e
    constructor <;> omega

set_option maxHeartbeats 2000000 in
lemma vs (f : V) : vec24Sum f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, vec24Sum, sum6, sum4, add_assoc]
  rfl

lemma vb (w : Fin 24 → Bool) : vec24Sum (fun i => boolToInt (w i)) = (golayWeight w : ℤ) := by
  have e (c : C) : sum4 (fun i => boolToInt (c i)) = (colWeight c : ℤ) := by
    rw [rep c]
    generalize c 0 = a, c 1 = b, c 2 = d, c 3 = f
    revert a b d f; decide
  unfold golayWeight
  simp only [Nat.cast_add, ← e]
  rfl

lemma va (f g : V) : vec24Sum (fun i => f i + g i) = vec24Sum f + vec24Sum g := by
  simp [vs, Finset.sum_add_distrib]
lemma vm (c : ℤ) (f : V) : vec24Sum (fun i => c * f i) = c * vec24Sum f := by
  simp [vs, Finset.mul_sum]
lemma vc (c : ℤ) : vec24Sum (fun _ => c) = 24 * c := by simp [vs]
lemma vl {f g : V} (h : ∀ i, f i ≤ g i) : vec24Sum f ≤ vec24Sum g := by
  rw [vs,vs]; exact Finset.sum_le_sum fun i _ => h i

def oddB (z : ℤ) := decide (z % 2 = 1)
def word (x : V) (m : Bool) := fun i => oddB ((x i - boolToInt m) / 2)
def Form (x : V) (m : Bool) (w : Fin 24 → Bool) (k : V) :=
  ∀ i, x i = boolToInt m + 2 * boolToInt (w i) + 4 * k i

lemma formSum {x k : V} {m w} (h : Form x m w k) (g : inGolay w) :
    vec24Sum x % 8 = 4 * boolToInt m ↔ oddB (vec24Sum k) = m := by
  have l := (gp w g).1
  rw [funext h, va, va, vc, vm, vb, vm]
  cases m <;> simp [boolToInt, oddB] <;> omega

lemma decomp (x : V) (hx : inLeech x) :
    ∃ m w k, Form x m w k ∧ inGolay w ∧ oddB (vec24Sum k) = m := by
  obtain ⟨m,h,g,s⟩ := hx
  let k := fun i => (x i - boolToInt m) / 4
  have f : Form x m (word x m) k := by
    intro i; have := h i
    cases m <;> simp [word, k, boolToInt, oddB] at this ⊢ <;> split <;> omega
  exact ⟨m,_,k,f,g,(formSum f g).mp s⟩

lemma pack {x k : V} {m w} (h : Form x m w k) (g : inGolay w)
    (s : oddB (vec24Sum k) = m) : inLeech x := by
  refine ⟨m, ?_, ?_, (formSum h g).mpr s⟩
  · intro i; rw [h]; cases m <;> simp [boolToInt] <;> omega
  · have e : word x m = w := by
      funext i; unfold word; rw [h]; cases w i <;> simp [boolToInt,oddB] <;> omega
    exact show inGolay (word x m) from e.symm ▸ g

lemma zeroL : inLeech (fun _ => 0) := by exact ⟨false,fun _ => rfl,gz,by decide⟩

lemma oddAdd (x y : ℤ) : oddB (x + y) = (oddB x ^^ oddB y) := by
  unfold oddB
  by_cases a : x % 2 = 1 <;> by_cases b : y % 2 = 1 <;> simp [a,b] <;> omega

lemma oddEq {x y : ℤ} (h : x % 2 = y % 2) : oddB x = oddB y := by simp [oddB,h]

lemma negL (x : V) (hx : inLeech x) : inLeech (vecNeg x) := by
  obtain ⟨m,h,g,s⟩ := hx
  have gm : inGolay (fun _ => m) := by cases m; exact gz; exact go
  have e : word (vecNeg x) m = fun i => word x m i ^^ m := by
    funext i; have := h i
    have e : oddB (boolToInt m) = m := by cases m <;> rfl
    unfold word vecNeg
    conv_rhs => rhs; rw [← e]
    rw [← oddAdd]; apply oddEq; cases m <;> simp [boolToInt] at this ⊢ <;> omega
  refine ⟨m,?_,show inGolay (word (vecNeg x) m) from e.symm ▸ gx _ _ g gm,?_⟩
  · intro i; have := h i; cases m <;> simp [vecNeg,boolToInt] at * <;> omega
  · have eq : vec24Sum (vecNeg x) = -vec24Sum x := by simp [vs,vecNeg]
    rw [eq]; cases m <;> simp [boolToInt] at s ⊢ <;> omega

lemma addL (x y : V) (hx : inLeech x) (hy : inLeech y) : inLeech (vecAdd x y) := by
  obtain ⟨m,h,g,s⟩ := hx
  obtain ⟨n,k,l,t⟩ := hy
  have gm : inGolay (fun _ => m && n) := by cases (m && n); exact gz; exact go
  have e : word (vecAdd x y) (m ^^ n) = fun i => (word x m i ^^ word y n i) ^^ (m && n) := by
    funext i; have hx := h i; have hy := k i
    have e : oddB (boolToInt (m && n)) = (m && n) := by cases (m && n) <;> rfl
    unfold word vecAdd
    conv_rhs => rhs; rw [← e]
    rw [← oddAdd,← oddAdd]; apply oddEq
    cases m <;> cases n <;> simp [boolToInt] at hx hy ⊢ <;> omega
  refine ⟨m ^^ n, ?_, show inGolay (word (vecAdd x y) (m ^^ n)) from
    e.symm ▸ gx _ _ (gx (word x m) (word y n) g l) gm, ?_⟩
  · intro i; have hx := h i; have hy := k i
    cases m <;> cases n <;> simp [vecAdd,boolToInt] at hx hy ⊢ <;> omega
  · unfold vecAdd; rw [va]; cases m <;> cases n <;> simp [boolToInt] at s t ⊢ <;> omega

lemma posSq (z : ℤ) (hz : z ≠ 0) : 1 ≤ z * z := by
  have := mul_self_pos.mpr hz; omega

lemma evenSq (k : V) (h : oddB (vec24Sum k) = false) : sqNorm k % 2 = 0 := by
  have d (i : Fin 24) : ∃ t, k i * k i = k i + 2 * t := by
    have e : k i = 2 * (k i / 2) ∨ k i = 2 * (k i / 2) + 1 := by omega
    rcases e with e | e
    · exact ⟨2 * (k i / 2)^2 - k i / 2, by generalize k i / 2 = a at *; rw [e]; ring⟩
    · exact ⟨2 * (k i / 2)^2 + k i / 2, by generalize k i / 2 = a at *; rw [e]; ring⟩
  choose t ht using d
  unfold sqNorm; simp only [ht]; rw [va,vm]; simp [oddB] at h; omega

lemma normL (x : V) (hx : inLeech x) :
    sqNorm x % 16 = 0 ∧ (x ≠ (fun _ => 0) → 32 ≤ sqNorm x) := by
  obtain ⟨m,w,k,f,g,s⟩ := decomp x hx
  obtain ⟨d,l⟩ := gp w g
  cases m
  · have eq (i) : x i * x i =
        4 * boolToInt (w i) + 16 * (boolToInt (w i) * k i + k i * k i) := by
      rw [f]; cases w i <;> simp [boolToInt] <;> ring
    constructor
    · unfold sqNorm; simp only [eq]; rw [va,vm,vb,vm]; omega
    intro ne
    by_cases z : w = fun _ => false
    · have e (i) : x i = 4 * k i := by simpa [z,boolToInt] using f i
      have n : 0 < sqNorm k := by
        have hn : ∃ i, k i ≠ 0 := by
          by_contra! h; apply ne; funext i; simp [e,h]
        obtain ⟨i,hi⟩ := hn
        unfold sqNorm; rw [vs]
        exact Finset.sum_pos' (fun j _ => mul_self_nonneg (k j))
          ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
      have b := evenSq k s
      have r : sqNorm x = 16 * sqNorm k := by
        unfold sqNorm; rw [← vm]; congr 1; funext i; rw [e]; ring
      omega
    · have h : vec24Sum (fun i => 4 * boolToInt (w i)) ≤ sqNorm x := by
        apply vl; intro i; have a := f i
        cases e : w i <;> simp [e,boolToInt] at a ⊢
        · exact mul_self_nonneg _
        · rcases (show x i ≤ -2 ∨ 2 ≤ x i by omega) with b | b <;> nlinarith
      rw [vm,vb] at h; specialize l z; omega
  · have eq (i) : x i * x i = 1 + 8 * boolToInt (w i) + 8 * k i +
        16 * (boolToInt (w i) * k i + k i * k i) := by
      rw [f]; cases w i <;> simp [boolToInt] <;> ring
    have b : sqNorm x % 16 = 0 := by
      unfold sqNorm; simp only [eq]; rw [va,va,va,vc,vm,vb,vm,vm]
      simp [oddB] at s; omega
    refine ⟨b,fun _ => ?_⟩
    have h : vec24Sum (fun _ => 1) ≤ sqNorm x := by
      apply vl; intro i; apply posSq; rw [f]; simp [boolToInt]; omega
    rw [vc] at h; omega

lemma mins :
    inLeech leechMin1 ∧ sqNorm leechMin1 = 32 ∧
    inLeech leechMin2 ∧ sqNorm leechMin2 = 32 ∧
    inLeech leechMin3 ∧ sqNorm leechMin3 = 32 := by
  refine ⟨⟨false, ?_, ⟨false, ?_, ?_, 0, 0, 0, ?_⟩, ?_⟩, ?_,
    ⟨false, ?_, ⟨false, ?_, ?_, 0, 0, 0, ?_⟩, ?_⟩, ?_,
    ⟨true, ?_, ⟨false, ?_, ?_, 0, 0, 0, ?_⟩, ?_⟩, ?_⟩ <;> decide

lemma uniqueL (r x y : V) (hx : inLeech x) (hy : inLeech y)
    (a : sqDist r x < 8) (b : sqDist r y < 8) : x = y := by
  by_contra h
  have n : vecAdd x (vecNeg y) ≠ fun _ => 0 := by
    intro e; apply h; funext i; have := congrFun e i; simp [vecAdd,vecNeg] at this; omega
  have l := (normL _ (addL _ _ hx (negL _ hy))).2 n
  have u : sqNorm (vecAdd x (vecNeg y)) ≤ 2 * sqDist r x + 2 * sqDist r y := by
    unfold sqDist; rw [← vm,← vm,← va]; apply vl; intro i
    simp only [vecAdd,vecNeg]; nlinarith [sq_nonneg (2 * r i - x i - y i)]
  omega

abbrev Q := ℤ × ℤ × ℤ × ℤ
def cost (r x : ℤ) := (r - x) * (r - x)
structure Good (r a : ℤ) (q : Q) : Prop where
  first : q.1 = a + 4 * q.2.1
  second : q.2.2.1 = a + 4 * q.2.2.2
  flip : oddB q.2.2.2 = !(oddB q.2.1)
  best : ∀ k, cost r q.1 ≤ cost r (a + 4 * k)
  next : ∀ k, oddB k ≠ oddB q.2.1 → cost r q.2.2.1 ≤ cost r (a + 4 * k)

lemma compareCost (r x y : ℤ) (h : (x ≤ y ∧ 2 * r ≤ x + y) ∨ (y ≤ x ∧ x + y ≤ 2 * r)) :
    cost r x ≤ cost r y := by
  unfold cost
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

lemma good (r a : ℤ) : Good r a (quant1 r a) := by
  unfold quant1; dsimp only; constructor
  · rfl
  · rfl
  · apply Bool.eq_iff_iff.mpr; dsimp only; split <;> simp [oddB] <;> omega
  · intro k; apply compareCost; dsimp only; omega
  · intro k hk; have : k ≠ (r - a + 2) / 4 := fun e => hk (congrArg oddB e)
    apply compareCost; dsimp only; split <;> omega

def Valid (m : Bool) (c : C) (t : Bool) (x : D) : Prop :=
  ∃ k : D, (∀ i, x i = boolToInt m + 2 * boolToInt (c i) + 4 * k i) ∧
    colParity (fun i => oddB (k i)) = t
def dist4 (r x : D) := sum4 (fun i => cost (r i) (x i))
def Spec (r : D) (m : Bool) (c : C) (t : Bool) (z : D × ℤ) :=
  Valid m c t z.1 ∧ z.2 = dist4 r z.1 ∧ ∀ x, Valid m c t x → z.2 ≤ dist4 r x

set_option maxHeartbeats 3000000 in
lemma col (r : D) (m : Bool) (c : C) (t : Bool) :
    Spec r m c t (colDecode4 r m c t) := by
  have h0 := good (r 0) (boolToInt m + 2 * boolToInt (c 0))
  have h1 := good (r 1) (boolToInt m + 2 * boolToInt (c 1))
  have h2 := good (r 2) (boolToInt m + 2 * boolToInt (c 2))
  have h3 := good (r 3) (boolToInt m + 2 * boolToInt (c 3))
  unfold colDecode4; dsimp only
  generalize quant1 (r 0) (boolToInt m + 2 * boolToInt (c 0)) = q0 at h0 ⊢
  generalize quant1 (r 1) (boolToInt m + 2 * boolToInt (c 1)) = q1 at h1 ⊢
  generalize quant1 (r 2) (boolToInt m + 2 * boolToInt (c 2)) = q2 at h2 ⊢
  generalize quant1 (r 3) (boolToInt m + 2 * boolToInt (c 3)) = q3 at h3 ⊢
  have alt (k : D) (hk : colParity (fun i => oddB (k i)) = t)
      (ne : ((oddB q0.2.1 ^^ oddB q1.2.1) ^^ (oddB q2.2.1 ^^ oddB q3.2.1)) ≠ t) :
      oddB (k 0) ≠ oddB q0.2.1 ∨ oddB (k 1) ≠ oddB q1.2.1 ∨
      oddB (k 2) ≠ oddB q2.2.1 ∨ oddB (k 3) ≠ oddB q3.2.1 := by
    contrapose! ne
    simpa only [colParity, ne.1, ne.2.1, ne.2.2.1, ne.2.2.2] using hk
  have fp (i j k l) : colParity (fun r => oddB (four i j k l r)) =
      ((oddB i ^^ oddB j) ^^ (oddB k ^^ oddB l)) := rfl
  split_ifs with a b d e
  refine ⟨⟨four q0.2.1 q1.2.1 q2.2.1 q3.2.1, ?_, ?_⟩, rfl, ?_⟩
  rotate_left 3
  refine ⟨⟨four q0.2.2.2 q1.2.1 q2.2.1 q3.2.1, ?_, ?_⟩, rfl, ?_⟩
  rotate_left 3
  refine ⟨⟨four q0.2.1 q1.2.2.2 q2.2.1 q3.2.1, ?_, ?_⟩, rfl, ?_⟩
  rotate_left 3
  refine ⟨⟨four q0.2.1 q1.2.1 q2.2.2.2 q3.2.1, ?_, ?_⟩, rfl, ?_⟩
  rotate_left 3
  refine ⟨⟨four q0.2.1 q1.2.1 q2.2.1 q3.2.2.2, ?_, ?_⟩, rfl, ?_⟩
  all_goals
    first
    | (intro i; fin_cases i <;> first | exact h0.first | exact h0.second | exact h1.first | exact h1.second | exact h2.first | exact h2.second | exact h3.first | exact h3.second)
    | (rw [fp]
       first
       | exact a
       | (simp only [h0.flip, h1.flip, h2.flip, h3.flip]
          change ((oddB q0.2.1 ^^ oddB q1.2.1) ^^ (oddB q2.2.1 ^^ oddB q3.2.1)) ≠ t at a
          clear alt; revert a
          generalize oddB q0.2.1 = u, oddB q1.2.1 = v, oddB q2.2.1 = w, oddB q3.2.1 = z
          revert u v w z t; decide))
    | (rintro x ⟨k, hk, ht⟩
       simp only [dist4, sum4, hk, cost]
       have l0 := h0.best (k 0); have l1 := h1.best (k 1)
       have l2 := h2.best (k 2); have l3 := h3.best (k 3)
       unfold cost at l0 l1 l2 l3
       first
       | omega
       | (rcases alt k ht a with n | n | n | n
          · have l := h0.next _ n; unfold cost at l; omega
          · have l := h1.next _ n; unfold cost at l; omega
          · have l := h2.next _ n; unfold cost at l; omega
          · have l := h3.next _ n; unfold cost at l; omega))

def Wins {A I : Type} (f : I → A × ℤ) (z : A × ℤ) :=
  (∃ i, z = f i) ∧ ∀ i, z.2 ≤ (f i).2

lemma pick {A : Type} (x y : A × ℤ) :
    (pickBest x y = x ∨ pickBest x y = y) ∧ (pickBest x y).2 ≤ x.2 ∧ (pickBest x y).2 ≤ y.2 := by
  unfold pickBest; split_ifs with h
  · exact ⟨Or.inl rfl, le_rfl, h⟩
  · exact ⟨Or.inr rfl, by omega, le_rfl⟩

lemma winB {A : Type} (f : Bool → A × ℤ) : Wins f (minOverBool f) := by
  have h := pick (f false) (f true)
  exact ⟨by rcases h.1 with ha | ha <;> [exact ⟨false, ha⟩; exact ⟨true, ha⟩],
    fun i => by cases i <;> [exact h.2.1; exact h.2.2]⟩

lemma winF {A : Type} (f : Fin 4 → A × ℤ) : Wins f (minOverFin4 f) := by
  unfold minOverFin4
  have h01 := pick (f 0) (f 1)
  have h23 := pick (f 2) (f 3)
  have h := pick (pickBest (f 0) (f 1)) (pickBest (f 2) (f 3))
  constructor
  · rcases h.1 with ha | ha <;> rw [ha]
    · rcases h01.1 with hb | hb <;> [exact ⟨0, hb⟩; exact ⟨1, hb⟩]
    · rcases h23.1 with hb | hb <;> [exact ⟨2, hb⟩; exact ⟨3, hb⟩]
  · intro i; fin_cases i
    · exact h.2.1.trans h01.2.1
    · exact h.2.1.trans h01.2.2
    · exact h.2.2.trans h23.2.1
    · exact h.2.2.trans h23.2.2

abbrev Grid := Fin 6 → D
abbrev State := Bool → Bool → Grid × ℤ
def par : ℕ → F → Bool
 | 0, _ => false
 | n + 1, f => par n f ^^ f (Fin.ofNat 6 n)
def total : ℕ → (Fin 6 → ℤ) → ℤ
 | 0, _ => 0
 | n + 1, f => total n f + f (Fin.ofNat 6 n)
def score (r : V) (x : Grid) (j : Fin 6) := dist4 (extractCol r j) (x j)
def Fits (m p : Bool) (h : Fin 6 → Fin 4) (n : ℕ) (x : Grid) (u v : F) :=
  ∀ j : Fin 6, j.val < n → Valid m (mogCol p (h j) (u j)) (v j) (x j)
def Inv (r : V) (m p : Bool) (h : Fin 6 → Fin 4) (n : ℕ) (s : State) :=
  (∀ a b, ∃ u v, par n u = a ∧ par n v = b ∧ Fits m p h n (s a b).1 u v ∧
    (s a b).2 = total n (score r (s a b).1)) ∧
  ∀ x u v, Fits m p h n x u v → (s (par n u) (par n v)).2 ≤ total n (score r x)
def start (r : V) (m p : Bool) (h : Fin 6 → Fin 4) : State := fun a b =>
  let z := colDecode4 (extractCol r 0) m (mogCol p (h 0) a) b
  (fun j => if j = 0 then z.1 else fun _ => 0, z.2)

lemma startOK {r : V} {m p : Bool} {h : Fin 6 → Fin 4} : Inv r m p h 1 (start r m p h) := by
  have e : Fin.ofNat 6 0 = 0 := rfl
  constructor
  · intro a b
    have l := col (extractCol r 0) m (mogCol p (h 0) a) b
    refine ⟨fun _ => a, fun _ => b, by simp [par], by simp [par], ?_, ?_⟩
    · intro j hj; have : j = 0 := by omega
      subst j; simpa [start] using l.1
    · simpa [start, total, score, e] using l.2.1
  · intro x u v f
    simpa [start, par, total, e, score] using
      (col (extractCol r 0) m (mogCol p (h 0) (u 0)) (v 0)).2.2 _ (f 0 (by decide))

lemma prevEq {n : ℕ} (hn : n ≤ 6) (u v : F) (e : ∀ j : Fin 6, j.val < n → u j = v j) :
    par n u = par n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l : (Fin.ofNat 6 n).val = n := Nat.mod_eq_of_lt (by omega)
    rw [par, par, ih (by omega) (fun j a => e j (by omega)), e _ (by omega)]

lemma sumEq {n : ℕ} (hn : n ≤ 6) (u v : Fin 6 → ℤ) (e : ∀ j : Fin 6, j.val < n → u j = v j) :
    total n u = total n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l : (Fin.ofNat 6 n).val = n := Nat.mod_eq_of_lt (by omega)
    rw [total, total, ih (by omega) (fun j a => e j (by omega)), e _ (by omega)]

lemma step {r : V} {m p : Bool} {h : Fin 6 → Fin 4} {s : State} {n : ℕ}
    (H : Inv r m p h n s) (j : Fin 6) (hj : j.val = n) :
    Inv r m p h (n + 1) (dpStepCol s j (extractCol r j) m p (h j)) := by
  have je : Fin.ofNat 6 n = j := Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans hj.symm)
  let z := fun c d => colDecode4 (extractCol r j) m (mogCol p (h j) c) d
  let f : Bool → Bool → State := fun a b c d =>
    (fun i => if i = j then (z c d).1 else (s (a ^^ c) (b ^^ d)).1 i,
      (s (a ^^ c) (b ^^ d)).2 + (z c d).2)
  change Inv r m p h (n + 1) (fun a b => minOverBool fun c => minOverBool (f a b c))
  have cancel (x y : Bool) : (x ^^ y ^^ y) = x := by revert x y; decide
  constructor
  · intro a b
    obtain ⟨c,ec⟩ := (winB fun c => minOverBool (f a b c)).1
    obtain ⟨d,ed⟩ := (winB (f a b c)).1
    dsimp only
    rw [ec.trans ed]
    obtain ⟨u,v,eu,ev,fit,g⟩ := H.1 (a ^^ c) (b ^^ d)
    have l : Spec (extractCol r j) m (mogCol p (h j) c) d (z c d) := col _ _ _ _
    have upd (w : F) (t : Bool) : par (n + 1) (fun i => if i = j then t else w i) = (par n w ^^ t) := by
      rw [par,je,if_pos rfl,prevEq (by omega) _ w (by intro i hi; simp [show i ≠ j by omega])]
    refine ⟨fun i => if i = j then c else u i, fun i => if i = j then d else v i,
      by rw [upd,eu,cancel], by rw [upd,ev,cancel], ?_, ?_⟩
    · intro i hi
      by_cases e : i = j
      · subst i; simpa [f] using l.1
      · simpa [f,e] using fit i (by omega)
    · dsimp only [f]
      rw [total,je,g,l.2.1]
      apply congrArg₂ (· + ·)
      · apply sumEq (by omega); intro i hi; simp [score, show i ≠ j by omega]
      · simp [score]
  · intro x u v fit
    rw [par,par,total,je]
    let a := par n u ^^ u j
    let b := par n v ^^ v j
    refine ((winB fun c => minOverBool (f a b c)).2 (u j)).trans ?_
    refine ((winB (f a b (u j))).2 (v j)).trans ?_
    dsimp only [f,a,b]
    rw [cancel,cancel]
    exact add_le_add (H.2 x u v (fun i hi => fit i (by omega)))
      ((col (extractCol r j) m (mogCol p (h j) (u j)) (v j)).2.2 _ (fit j (by omega)))

def flat {α : Type} (g : Fin 6 → Fin 4 → α) (i : Fin 24) :=
  g ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩

lemma extFlat {α : Type} (g : Fin 6 → Fin 4 → α) (j : Fin 6) : extractCol (flat g) j = g j := by
  funext r
  simp only [extractCol, flat, mogIdx]
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

lemma sumScore (r x : V) :
    total 6 (score r (extractCol x)) = sqDist r x := by
  change 0 + dist4 (extractCol r 0) (extractCol x 0) + _ + _ + _ + _ + _ = _
  rw [zero_add]; rfl

lemma parSix (u : F) : par 6 u = parity u := by
  change (false ^^ u 0 ^^ u 1 ^^ u 2 ^^ u 3 ^^ u 4 ^^ u 5) = _
  simp [parity]

lemma oddSum (k : V) :
    oddB (vec24Sum k) = par 6 (fun j => colParity (fun r => oddB (extractCol k j r))) := by
  simp only [parSix, parity, colParity, extractCol, vec24Sum, sum6, sum4, oddAdd, Bool.xor_assoc]

lemma sound (x : V) (m p : Bool) (a b c : Fin 4) (u v : F)
    (hu : par 6 u = p) (hv : par 6 v = m)
    (hf : Fits m p (hexacodeWord a b c) 6 (extractCol x) u v) : inLeech x := by
  let y := fun j => mogCol p (hexacodeWord a b c j) (u j)
  choose k hk hp using fun j => hf j (by omega)
  have hc (j) : colParity (extractCol (flat y) j) = p ∧
      colProj (extractCol (flat y) j) = hexacodeWord a b c j ∧ extractCol (flat y) j 0 = u j :=
    (mog _ _ _ _).mpr (extFlat y j)
  apply pack (m := m) (w := flat y) (k := flat k)
  · intro i
    have e := hk ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
    simp only [extractCol,idx] at e
    exact e
  · refine ⟨p,fun j => (hc j).1,?_,a,b,c,fun j => (hc j).2.1⟩
    simp only [fun j => (hc j).2.2]
    rwa [parSix] at hu
  · rw [oddSum]
    simp only [extFlat,hp]
    exact hv

lemma complete (x : V) (hx : inLeech x) :
    ∃ m p a b c u v, par 6 u = p ∧ par 6 v = m ∧
      Fits m p (hexacodeWord a b c) 6 (extractCol x) u v := by
  obtain ⟨m,w,k,f,⟨p,h,t,a,b,c,l⟩,s⟩ := decomp x hx
  let u := fun j => extractCol w j 0
  let v := fun j => colParity (fun r => oddB (extractCol k j r))
  refine ⟨m,p,a,b,c,u,v,by rw [parSix]; exact t, (oddSum k).symm.trans s, ?_⟩
  intro j _
  have e : extractCol w j = mogCol p (hexacodeWord a b c j) (u j) :=
    (mog _ _ _ _).mp ⟨h j,l j,rfl⟩
  rw [← e]
  exact ⟨extractCol k j,fun i => f (mogIdx j i),rfl⟩

def Branch (r : V) (m p : Bool) (h : Fin 6 → Fin 4) (z : V × ℤ) :=
  (inLeech z.1 ∧ z.2 = sqDist r z.1) ∧
  ∀ x u v, par 6 u = p → par 6 v = m → Fits m p h 6 (extractCol x) u v → z.2 ≤ sqDist r x

lemma finish {r : V} {m p : Bool} {a b c : Fin 4} {s : State}
    (hi : Inv r m p (hexacodeWord a b c) 6 s) :
    Branch r m p (hexacodeWord a b c) (flat (s p m).1,(s p m).2) := by
  obtain ⟨u,v,hu,hv,hf,hc⟩ := hi.1 p m
  have e : extractCol (flat (s p m).1) = (s p m).1 := funext (extFlat _)
  refine ⟨⟨sound _ m p a b c u v hu hv ?_,?_⟩,?_⟩
  · rwa [e]
  · dsimp only; rw [← sumScore,e,hc]
  · intro x l k hl hk f
    have z := hi.2 (extractCol x) l k f
    rw [hl,hk,sumScore] at z; exact z

lemma branch (r : V) (m p : Bool) (a b c : Fin 4) :
    Branch r m p (hexacodeWord a b c) (hexBranchDecode r m p a b c) := by
  have h : Inv r m p (hexacodeWord a b c) 1 (start r m p (hexacodeWord a b c)) := startOK
  exact finish (step (step (step (step (step h 1 rfl) 2 rfl) 3 rfl) 4 rfl) 5 rfl)

lemma keep {I : Type} {f : I → V × ℤ} {z : V × ℤ} {r : V}
    (h : Wins f z) (e : ∀ i, inLeech (f i).1 ∧ (f i).2 = sqDist r (f i).1) :
    inLeech z.1 ∧ z.2 = sqDist r z.1 := by
  obtain ⟨i,rfl⟩ := h.1
  exact e i

lemma ml (r : V) :
    inLeech (leechDecode r) ∧ ∀ x, inLeech x → sqDist r (leechDecode r) ≤ sqDist r x := by
  let f := fun m p a b => minOverFin4 (hexBranchDecode r m p a b)
  let g := fun m p a => minOverFin4 (f m p a)
  let h := fun m p => minOverFin4 (g m p)
  let k := fun m => minOverBool (h m)
  have e : inLeech (minOverBool k).1 ∧ (minOverBool k).2 = sqDist r (minOverBool k).1 :=
    keep (winB k) fun m => keep (winB (h m)) fun p => keep (winF (g m p)) fun a =>
      keep (winF (f m p a)) fun b => keep (winF (hexBranchDecode r m p a b)) fun c =>
        (branch r m p a b c).1
  refine ⟨e.1,fun x hx => ?_⟩
  obtain ⟨m,p,a,b,c,u,v,hu,hv,hf⟩ := complete x hx
  change sqDist r (minOverBool k).1 ≤ _
  rw [← e.2]
  exact ((winB k).2 m).trans (((winB (h m)).2 p).trans (((winF (g m p)).2 a).trans
    (((winF (f m p a)).2 b).trans (((winF (hexBranchDecode r m p a b)).2 c).trans
      ((branch r m p a b c).2 x u v hu hv hf)))))

lemma bdd (v e : V) (hv : inLeech v) (he : sqNorm e < 8) :
    leechDecode (vecAdd v e) = v := by
  have h := ml (vecAdd v e)
  have d : sqDist (vecAdd v e) v < 8 := by simpa [sqDist,vecAdd,sqNorm] using he
  exact uniqueL _ _ _ h.1 hv (lt_of_le_of_lt (h.2 v hv) d) d

end OMA.S_mo_84586.Helper

open OMA.S_mo_84586 OMA.S_mo_84586.Helper

theorem OMA.solution : type_of% @OMA.S_mo_84586.main := by
  have a : sqNorm errWeight7A = 7 := by decide
  have b : sqNorm errWeight7B = 7 := by decide
  have ha : sqNorm errWeight7A < 8 := by omega
  have hb : sqNorm errWeight7B < 8 := by omega
  have x := mins.1
  have y := mins.2.2.1
  have z := mins.2.2.2.2.1
  exact ⟨⟨hex_prop,gz,gx,gp⟩,⟨zeroL,negL,addL,normL,mins,uniqueL⟩,
    ⟨fun r => (ml r).1,fun r => (ml r).2,bdd⟩,
    ⟨a,b,bdd _ _ x ha,bdd _ _ x hb,bdd _ _ y ha,bdd _ _ y hb,bdd _ _ z ha,bdd _ _ z hb⟩⟩
