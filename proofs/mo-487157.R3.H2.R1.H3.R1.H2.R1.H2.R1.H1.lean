import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1
namespace BalancedResidue
abbrev Point := Nat × Nat
def cnt (l : List Nat) (j : Nat) := l.countP (fun x => x == j)
def highCnt (l : List Nat) (r : Nat) := l.countP (fun x => x < r)
def cycles (m : Nat) : Nat → List Nat
| 0 => []
| q+1 => cycles m q ++ List.range m
def axis (m q r : Nat) := cycles m q ++ List.range r
theorem range_cnt (n j : Nat) : cnt (List.range n) j = if j < n then 1 else 0 := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [List.range_succ]
    simp only [cnt, List.countP_append, List.countP_cons, List.countP_nil] at *
    rw [ih]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega
theorem range_high (n r : Nat) : highCnt (List.range n) r = min n r := by
  induction n with
  | zero => simp [highCnt]
  | succ n ih =>
    rw [List.range_succ]
    simp only [highCnt, List.countP_append, List.countP_cons, List.countP_nil] at *
    rw [ih]
    simp only [decide_eq_true_eq]
    split <;> omega
theorem cycles_cnt (m q j : Nat) (hj : j < m) : cnt (cycles m q) j = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [cycles]
    simp only [cnt, List.countP_append]
    change cnt (cycles m q) j + cnt (List.range m) j = q + 1
    rw [ih, range_cnt, if_pos hj]
theorem cycles_high (m q r : Nat) (hr : r ≤ m) : highCnt (cycles m q) r = q*r := by
  induction q with
  | zero => simp [cycles, highCnt]
  | succ q ih =>
    rw [cycles]
    simp only [highCnt, List.countP_append]
    change highCnt (cycles m q) r + highCnt (List.range m) r = (q+1)*r
    rw [ih, range_high, Nat.min_eq_right hr, Nat.add_mul]
    simp
theorem axis_cnt (m q r j : Nat) (hj : j < m) :
    cnt (axis m q r) j = q + (if j < r then 1 else 0) := by
  unfold axis
  simp only [cnt, List.countP_append]
  change cnt (cycles m q) j + cnt (List.range r) j = _
  rw [cycles_cnt m q j hj, range_cnt]
theorem axis_high (m q r : Nat) (hr : r ≤ m) :
    highCnt (axis m q r) r = r*(q+1) := by
  unfold axis
  simp only [highCnt, List.countP_append]
  change highCnt (cycles m q) r + highCnt (List.range r) r = _
  rw [cycles_high m q r hr, range_high, Nat.min_self, Nat.mul_add]
  simp [Nat.mul_comm]
theorem cycles_length (m q : Nat) : (cycles m q).length = q*m := by
  induction q with
  | zero => simp [cycles]
  | succ q ih => simp [cycles, ih, Nat.add_mul]
theorem axis_length (m q r : Nat) : (axis m q r).length = q*m+r := by
  simp [axis, cycles_length]

def cart (a b : List Nat) : List Point := a.flatMap fun x => b.map fun y => (x,y)
theorem cart_count (a b : List Nat) (P Q : Nat → Bool) :
    (cart a b).countP (fun z => P z.1 && Q z.2) = a.countP P * b.countP Q := by
  induction a with
  | nil => simp [cart]
  | cons x xs ih =>
    simp only [cart, List.flatMap_cons, List.countP_append, List.countP_map, Function.comp_def, List.countP_cons] at *
    rw [ih]
    by_cases hx : P x = true
    · simp [hx, Nat.add_mul, Nat.add_comm]
    · have hfalse : P x = false := by cases h : P x <;> simp_all
      simp [hfalse]
def col (s : List Point) (j : Nat) := s.countP fun z => z.1 == j
def row (s : List Point) (j : Nat) := s.countP fun z => z.2 == j
def hh (s : List Point) (r : Nat) := s.countP fun z => z.1 < r && z.2 < r


def board (m q r : Nat) : List Point := cart (axis m q r) (axis m q r)
theorem col_board (m q r j : Nat) (hj : j < m) :
    col (board m q r) j = (q*m+r)*(q + (if j < r then 1 else 0)) := by
  unfold col board
  have h := cart_count (axis m q r) (axis m q r) (fun x => x == j) (fun _ => true)
  simp only [Bool.and_true, List.countP_true] at h
  rw [h]
  change cnt (axis m q r) j * (axis m q r).length = _
  rw [axis_cnt m q r j hj, axis_length, Nat.mul_comm]
theorem row_board (m q r j : Nat) (hj : j < m) :
    row (board m q r) j = (q*m+r)*(q + (if j < r then 1 else 0)) := by
  unfold row board
  have h := cart_count (axis m q r) (axis m q r) (fun _ => true) (fun y => y == j)
  simp only [Bool.true_and, List.countP_true] at h
  rw [h]
  change (axis m q r).length * cnt (axis m q r) j = _
  rw [axis_cnt m q r j hj, axis_length]
theorem hh_board (m q r : Nat) (hr : r ≤ m) :
    hh (board m q r) r = (r*(q+1))*(r*(q+1)) := by
  unfold hh board
  rw [cart_count (axis m q r) (axis m q r) (fun x => decide (x < r)) (fun y => decide (y < r))]
  change highCnt (axis m q r) r * highCnt (axis m q r) r = _
  rw [axis_high m q r hr]
def Good (m : Nat) (s : List Point) := ∀ z ∈ s, z.1 < m ∧ z.2 < m
def Balanced (m q : Nat) (s : List Point) := ∀ j < m,
    q ≤ col s j ∧ col s j ≤ q+1 ∧ q ≤ row s j ∧ row s j ≤ q+1
structure ResPerm (m : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  hf : ∀ x < m, f x < m
  hg : ∀ x < m, g x < m
  left : ∀ x < m, g (f x) = x
  right : ∀ x < m, f (g x) = x
def place {m : Nat} (u v : ResPerm m) (s : List Point) :=
  s.map (fun z => (u.f z.1, v.f z.2))
def swap (s : List Point) := s.map (fun z => (z.2,z.1))
theorem col_place {m : Nat} (u v : ResPerm m) (s : List Point) (hs : Good m s)
    (j : Nat) (hj : j < m) :
    col (place u v s) j = col s (u.g j) := by
  unfold col place
  rw [List.countP_map]
  apply List.countP_congr
  intro z hz
  simp only [Function.comp_def, beq_iff_eq]
  constructor
  · intro h
    rw [← h, u.left z.1 (hs z hz).1]
  · intro h
    rw [h, u.right j hj]
theorem row_place {m : Nat} (u v : ResPerm m) (s : List Point) (hs : Good m s)
    (j : Nat) (hj : j < m) :
    row (place u v s) j = row s (v.g j) := by
  unfold row place
  rw [List.countP_map]
  apply List.countP_congr
  intro z hz
  simp only [Function.comp_def, beq_iff_eq]
  constructor
  · intro h
    rw [← h, v.left z.2 (hs z hz).2]
  · intro h
    rw [h, v.right j hj]
theorem col_swap (s : List Point) (j : Nat) : col (swap s) j = row s j := by
  simp [col, row, swap, List.countP_map, Function.comp_def]
theorem row_swap (s : List Point) (j : Nat) : row (swap s) j = col s j := by
  simp [col, row, swap, List.countP_map, Function.comp_def]
theorem good_swap {m : Nat} (s : List Point) (hs : Good m s) : Good m (swap s) := by
  intro z hz
  simp only [swap, List.mem_map] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  exact ⟨(hs a ha).2,(hs a ha).1⟩
theorem bal_swap {m q : Nat} (s : List Point) (hs : Balanced m q s) : Balanced m q (swap s) := by
  intro j hj
  rw [col_swap, row_swap]
  exact ⟨(hs j hj).2.2.1,(hs j hj).2.2.2,(hs j hj).1,(hs j hj).2.1⟩
theorem bal_place {m q : Nat} (u v : ResPerm m) (s : List Point) (hs : Good m s)
    (hb : Balanced m q s) : Balanced m q (place u v s) := by
  intro j hj
  rw [col_place u v s hs j hj, row_place u v s hs j hj]
  exact ⟨(hb (u.g j) (u.hg j hj)).1,(hb (u.g j) (u.hg j hj)).2.1,
    (hb (v.g j) (v.hg j hj)).2.2.1,(hb (v.g j) (v.hg j hj)).2.2.2⟩



theorem sum_lower (l : List Nat) (q : Nat) (h : ∀ a ∈ l, q ≤ a) :
    l.length*q ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, q ≤ b := fun b hb => h b (by simp [hb])
    have H := ih hl
    simp only [List.length_cons,List.sum_cons,Nat.add_mul]
    omega
theorem sum_upper (l : List Nat) (q : Nat) (h : ∀ a ∈ l, a ≤ q) :
    l.sum ≤ l.length*q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, b ≤ q := fun b hb => h b (by simp [hb])
    have H := ih hl
    simp only [List.length_cons,List.sum_cons,Nat.add_mul]
    omega
theorem saturate_lower (l : List Nat) (q : Nat) (h : ∀ a ∈ l, q ≤ a)
    (he : l.sum = l.length*q) : ∀ a ∈ l, a=q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, q ≤ b := fun b hb => h b (by simp [hb])
    have H := sum_lower l q hl
    simp only [List.length_cons,List.sum_cons,Nat.add_mul] at he
    have hae : a=q := by omega
    have hle : l.sum=l.length*q := by omega
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hae
    · exact ih hl hle b hb
theorem saturate_upper (l : List Nat) (q : Nat) (h : ∀ a ∈ l, a ≤ q)
    (he : l.sum = l.length*q) : ∀ a ∈ l, a=q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, b ≤ q := fun b hb => h b (by simp [hb])
    have H := sum_upper l q hl
    simp only [List.length_cons,List.sum_cons,Nat.add_mul] at he
    have hae : a=q := by omega
    have hle : l.sum=l.length*q := by omega
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hae
    · exact ih hl hle b hb
def Forced (m q r : Nat) (s : List Point) := ∀ j < m,
  col s j = q+(if j < r then 1 else 0) ∧ row s j = q+(if j < r then 1 else 0)
theorem force_tiles (m q r : Nat) (tiles : List (List Point))
    (hlen : tiles.length=q*m+r)
    (hbal : ∀ t ∈ tiles, Balanced m q t)
    (hpart : (tiles.flatMap id).Perm (board m q r)) :
    ∀ t ∈ tiles, Forced m q r t := by
  intro t ht j hj
  have hc := hpart.countP_eq (fun z => z.1 == j)
  have hy := hpart.countP_eq (fun z => z.2 == j)
  rw [List.countP_flatMap] at hc hy
  change (tiles.map (fun t => col t j)).sum = col (board m q r) j at hc
  change (tiles.map (fun t => row t j)).sum = row (board m q r) j at hy
  rw [col_board m q r j hj] at hc
  rw [row_board m q r j hj] at hy
  have hCL : ∀ a ∈ tiles.map (fun t => col t j), q ≤ a := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact (hbal u hu j hj).1
  have hCU : ∀ a ∈ tiles.map (fun t => col t j), a ≤ q+1 := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact (hbal u hu j hj).2.1
  have hRL : ∀ a ∈ tiles.map (fun t => row t j), q ≤ a := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact (hbal u hu j hj).2.2.1
  have hRU : ∀ a ∈ tiles.map (fun t => row t j), a ≤ q+1 := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact (hbal u hu j hj).2.2.2
  have hmC : col t j ∈ tiles.map (fun t => col t j) := List.mem_map.mpr ⟨t,ht,rfl⟩
  have hmR : row t j ∈ tiles.map (fun t => row t j) := List.mem_map.mpr ⟨t,ht,rfl⟩
  by_cases H : j < r
  · simp only [if_pos H] at hc hy ⊢
    exact ⟨saturate_upper _ _ hCU (by simpa [hlen] using hc) _ hmC,
      saturate_upper _ _ hRU (by simpa [hlen] using hy) _ hmR⟩
  · simp only [if_neg H, Nat.add_zero] at hc hy ⊢
    exact ⟨saturate_lower _ _ hCL (by simpa [hlen] using hc) _ hmC,
      saturate_lower _ _ hRL (by simpa [hlen] using hy) _ hmR⟩



def protoHH (s : List Point) (q : Nat) :=
  s.countP (fun z => col s z.1 == q+1 && row s z.2 == q+1)
theorem hh_place {m q r : Nat} (u v : ResPerm m) (s : List Point) (hs : Good m s)
    (hf : Forced m q r (place u v s)) : hh (place u v s) r = protoHH s q := by
  unfold hh protoHH place
  rw [List.countP_map]
  apply List.countP_congr
  intro z hz
  have hx := (hf (u.f z.1) (u.hf z.1 (hs z hz).1)).1
  have hy := (hf (v.f z.2) (v.hf z.2 (hs z hz).2)).2
  rw [col_place u v s hs (u.f z.1) (u.hf z.1 (hs z hz).1), u.left z.1 (hs z hz).1] at hx
  rw [row_place u v s hs (v.f z.2) (v.hf z.2 (hs z hz).2), v.left z.2 (hs z hz).2] at hy
  simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [hx, hy]
  constructor
  · rintro ⟨a,b⟩
    simp [a,b]
  · rintro ⟨a,b⟩
    constructor <;> (split at * <;> simp_all <;> omega)
theorem protoHH_swap (s : List Point) (q : Nat) : protoHH (swap s) q = protoHH s q := by
  unfold protoHH
  change (swap s).countP (fun z => col (swap s) z.1 == q+1 && row (swap s) z.2 == q+1) = _
  rw [show swap s = s.map (fun z => (z.2,z.1)) by rfl, List.countP_map]
  apply List.countP_congr
  intro z hz
  change (col (swap s) z.2 == q+1 && row (swap s) z.1 == q+1) = true ↔ _
  rw [col_swap, row_swap, Bool.and_comm]
def IsCopy (m : Nat) (proto t : List Point) : Prop :=
  ∃ u v : ResPerm m, t = place u v proto ∨ t = place u v (swap proto)
theorem copy_bal {m q : Nat} {s t : List Point} (hs : Good m s) (hb : Balanced m q s)
    (hc : IsCopy m s t) : Balanced m q t := by
  obtain ⟨u,v,h⟩ := hc
  rcases h with rfl | rfl
  · exact bal_place u v s hs hb
  · exact bal_place u v (swap s) (good_swap s hs) (bal_swap s hb)
theorem copy_hh {m q r : Nat} {s t : List Point} (hs : Good m s)
    (hc : IsCopy m s t) (hf : Forced m q r t) : hh t r = protoHH s q := by
  obtain ⟨u,v,h⟩ := hc
  rcases h with rfl | rfl
  · exact hh_place u v s hs hf
  · rw [hh_place u v (swap s) (good_swap s hs) hf, protoHH_swap]
theorem sum_const {α : Type} (l : List α) (f : α → Nat) (a : Nat)
    (h : ∀ x ∈ l, f x=a) : (l.map f).sum = l.length*a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl : ∀ z ∈ l, f z=a := fun z hz => h z (by simp [hz])
    simp [hx, ih hl, Nat.add_mul, Nat.add_comm]

-- Explicit Euclid property instead of Mathlib Nat.Prime (core-only).
def EuclidPrime (p : Nat) : Prop := ∀ a b : Nat, p ∣ a*b → p∣a ∨ p∣b
theorem balanced_impossible (p m q r : Nat) (hp : EuclidPrime p)
    (hr : 0 < r) (hrp : r < p) (hrm : r ≤ m) (hq : q+1 < p)
    (he : p=q*m+r) (s : List Point) (hs : Good m s) (hb : Balanced m q s)
    (tiles : List (List Point)) (hlen : tiles.length=p)
    (copies : ∀ t ∈ tiles, IsCopy m s t)
    (hpart : (tiles.flatMap id).Perm (board m q r)) : False := by
  have H := force_tiles m q r tiles (hlen.trans he) (fun t ht => copy_bal hs hb (copies t ht)) hpart
  have HH : ∀ t ∈ tiles, hh t r = protoHH s q := fun t ht => copy_hh hs (copies t ht) (H t ht)
  have heq := hpart.countP_eq (fun z => decide (z.1 < r) && decide (z.2 < r))
  rw [List.countP_flatMap] at heq
  change (tiles.map (fun t => hh t r)).sum = hh (board m q r) r at heq
  rw [sum_const tiles (fun t => hh t r) (protoHH s q) HH, hlen, hh_board m q r hrm] at heq
  have hd : p ∣ (r*(q+1))*(r*(q+1)) := ⟨protoHH s q, heq.symm⟩
  have hd2 : p ∣ r*(q+1) := by
    rcases hp _ _ hd with h | h <;> exact h
  rcases hp _ _ hd2 with h | h
  · have := Nat.le_of_dvd hr h
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos q) h
    omega


theorem cycles_map (m q : Nat) :
    cycles m q = (List.range (q*m)).map (fun x => x % m) := by
  induction q with
  | zero => simp [cycles]
  | succ q ih =>
    rw [cycles, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    rw [List.map_map]
    calc
      List.range m = List.map id (List.range m) := (List.map_id _).symm
      _ = _ := by
        apply List.map_congr_left
        intro a ha
        simp only [Function.comp_apply, id_eq]
        rw [Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt (List.mem_range.mp ha)]
theorem axis_map (m q r : Nat) (hr : r ≤ m) :
    axis m q r = (List.range (q*m+r)).map (fun x => x % m) := by
  rw [axis, cycles_map, List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  calc
    List.range r = List.map id (List.range r) := (List.map_id _).symm
    _ = _ := by
      apply List.map_congr_left
      intro a ha
      simp only [Function.comp_apply, id_eq]
      rw [Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp ha) hr)]
def residues (m : Nat) (s : List Point) := s.map fun z => (z.1 % m,z.2 % m)
theorem cart_residues (m : Nat) (a b : List Nat) :
    residues m (cart a b) = cart (a.map (fun x => x % m)) (b.map (fun x => x % m)) := by
  simp [residues, cart, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
theorem residue_board (m q r : Nat) (hr : r ≤ m) :
    board m q r = residues m (cart (List.range (q*m+r)) (List.range (q*m+r))) := by
  rw [cart_residues, board, ← axis_map m q r hr]
theorem residues_good {m : Nat} (s : List Point) (hm : m > 0) : Good m (residues m s) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact ⟨Nat.mod_lt _ hm,Nat.mod_lt _ hm⟩
theorem balanced_raw_partition (p m q r : Nat) (hp : EuclidPrime p)
    (hm : m > 0) (hr : 0 < r) (hrp : r < p) (hrm : r ≤ m) (hq : q+1 < p)
    (he : p=q*m+r) (s : List Point) (hb : Balanced m q (residues m s))
    (tiles : List (List Point)) (hlen : tiles.length=p)
    (copies : ∀ t ∈ tiles, IsCopy m (residues m s) (residues m t))
    (hpart : (tiles.flatMap id).Perm (cart (List.range p) (List.range p))) : False := by
  apply balanced_impossible p m q r hp hr hrp hrm hq he (residues m s) (residues_good s hm) hb
    (tiles.map (residues m)) (by simpa using hlen)
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact copies u hu
  · have H := hpart.map (fun z : Point => (z.1 % m,z.2 % m))
    rw [residue_board m q r hrm, ← he]
    have heq (ts : List (List Point)) :
        (ts.map (residues m)).flatMap id = (ts.flatMap id).map (fun z : Point => (z.1 % m,z.2 % m)) := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons,List.flatMap_cons,List.map_append,ih]
        rfl
    rw [heq]
    exact H


def wrap (m : Nat) (x : Int) : Nat := (x % ((↑m : Int))).toNat
theorem wrap_cast (m : Nat) (hm : m > 0) (x : Int) :
    (↑(wrap m x) : Int)=x%((↑m : Int)) := by
  unfold wrap
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  omega
theorem wrap_lt (m : Nat) (hm : m > 0) (x : Int) : wrap m x < m := by
  have h := Int.emod_nonneg x (b := (↑m : Int)) (by omega)
  exact (Int.toNat_lt h).mpr (Int.emod_lt_of_pos x (by omega))
theorem wrap_id (m x : Nat) (hx : x < m) : wrap m ((↑x : Int))=x := by
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega
theorem wrap_plus_left (m : Nat) (hm : m > 0) (x : Int) (t : Int) :
    wrap m ((↑(wrap m x) : Int)+t) = wrap m (x+t) := by
  rw [wrap_cast m hm x]
  unfold wrap
  rw [Int.emod_add_emod]
theorem wrap_minus_right (m : Nat) (hm : m > 0) (x : Int) (t : Int) :
    wrap m (t-(↑(wrap m x) : Int)) = wrap m (t-x) := by
  rw [wrap_cast m hm x]
  unfold wrap
  rw [Int.sub_emod t (x % ((↑m : Int))), Int.emod_emod, ← Int.sub_emod]
def affinePlus (m : Nat) (hm : m > 0) (t : Int) : ResPerm m where
  f x := wrap m ((↑x : Int)+t)
  g x := wrap m ((↑x : Int)+(-t))
  hf x h := wrap_lt m hm _
  hg x h := wrap_lt m hm _
  left x hx := by
    rw [wrap_plus_left m hm]
    have he : (↑x : Int)+t + -t = (↑x : Int) := by omega
    rw [he,wrap_id m x hx]
  right x hx := by
    rw [wrap_plus_left m hm]
    have he : (↑x : Int)+(-t)+t = (↑x : Int) := by omega
    rw [he,wrap_id m x hx]
def affineMinus (m : Nat) (hm : m > 0) (t : Int) : ResPerm m where
  f x := wrap m (t-(↑x : Int))
  g x := wrap m (t-(↑x : Int))
  hf x h := wrap_lt m hm _
  hg x h := wrap_lt m hm _
  left x hx := by
    rw [wrap_minus_right m hm]
    have he : t-(t-(↑x : Int))=(↑x : Int) := by omega
    rw [he,wrap_id m x hx]
  right x hx := by
    rw [wrap_minus_right m hm]
    have he : t-(t-(↑x : Int))=(↑x : Int) := by omega
    rw [he,wrap_id m x hx]


def rawAxis (neg : Bool) (t : Int) (x : Nat) : Int :=
  if neg then t-(↑x : Int) else (↑x : Int)+t
def resAxis (m : Nat) (hm : m > 0) (neg : Bool) (t : Int) : ResPerm m :=
  if neg then affineMinus m hm t else affinePlus m hm t
theorem axis_reduce (m : Nat) (hm : m > 0) (neg : Bool) (t : Int) (x : Nat)
    (hn : 0 ≤ rawAxis neg t x) :
    (rawAxis neg t x).toNat % m = (resAxis m hm neg t).f (x%m) := by
  have h1 : (↑((rawAxis neg t x).toNat % m) : Int) = (rawAxis neg t x) % (↑m : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hn]
  cases neg with
  | false =>
    simp only [rawAxis, Bool.false_eq_true, if_false] at h1
    change (rawAxis false t x).toNat % m = wrap m ((↑(x%m) : Int)+t)
    have h2 : (↑(wrap m ((↑(x%m) : Int)+t)) : Int) = ((↑x : Int)+t) % (↑m : Int) := by
      rw [wrap_cast m hm, Int.natCast_emod, Int.emod_add_emod]
    exact Int.ofNat_inj.mp (h1.trans h2.symm)
  | true =>
    simp only [rawAxis, if_true] at h1
    change (rawAxis true t x).toNat % m = wrap m (t-(↑(x%m) : Int))
    have h2 : (↑(wrap m (t-(↑(x%m) : Int))) : Int) = (t-(↑x : Int)) % (↑m : Int) := by
      rw [wrap_cast m hm, Int.natCast_emod, Int.sub_emod t ((↑x : Int) % (↑m : Int)), Int.emod_emod, ← Int.sub_emod]
    exact Int.ofNat_inj.mp (h1.trans h2.symm)
def rawMap (nx ny : Bool) (tx ty : Int) (s : List Point) : List Point :=
  s.map (fun z => ((rawAxis nx tx z.1).toNat,(rawAxis ny ty z.2).toNat))
def NonnegativeMap (nx ny : Bool) (tx ty : Int) (s : List Point) : Prop :=
  ∀ z ∈ s, 0 ≤ rawAxis nx tx z.1 ∧ 0 ≤ rawAxis ny ty z.2
def RawD4Copy (s t : List Point) : Prop :=
  ∃ nx ny : Bool, ∃ tx ty : Int,
    (NonnegativeMap nx ny tx ty s ∧ t = rawMap nx ny tx ty s) ∨
    (NonnegativeMap nx ny tx ty (swap s) ∧ t = rawMap nx ny tx ty (swap s))
theorem reduce_rawMap (m : Nat) (hm : m > 0) (nx ny : Bool) (tx ty : Int) (s : List Point)
    (hn : NonnegativeMap nx ny tx ty s) :
    residues m (rawMap nx ny tx ty s) =
      place (resAxis m hm nx tx) (resAxis m hm ny ty) (residues m s) := by
  simp only [residues, rawMap, place, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro z hz
  exact Prod.ext (axis_reduce m hm nx tx z.1 (hn z hz).1)
    (axis_reduce m hm ny ty z.2 (hn z hz).2)
theorem residues_swap (m : Nat) (s : List Point) :
    residues m (swap s) = swap (residues m s) := by
  simp [residues,swap,List.map_map,Function.comp_def]
theorem rawD4_residueCopy (m : Nat) (hm : m > 0) (s t : List Point) (hc : RawD4Copy s t) :
    IsCopy m (residues m s) (residues m t) := by
  obtain ⟨nx,ny,tx,ty,h⟩ := hc
  refine ⟨resAxis m hm nx tx,resAxis m hm ny ty,?_⟩
  rcases h with ⟨hn,rfl⟩ | ⟨hn,rfl⟩
  · exact Or.inl (reduce_rawMap m hm nx ny tx ty s hn)
  · exact Or.inr ((reduce_rawMap m hm nx ny tx ty (swap s) hn).trans (by rw [residues_swap]))
theorem balanced_d4_partition (p m : Nat) (hp : EuclidPrime p)
    (hm : 1 < m) (hmp : m < p)
    (s : List Point) (hb : Balanced m (p/m) (residues m s))
    (tiles : List (List Point)) (hlen : tiles.length=p)
    (copies : ∀ t ∈ tiles, RawD4Copy s t)
    (hpart : (tiles.flatMap id).Perm (cart (List.range p) (List.range p))) : False := by
  have hm0 : 0 < m := by omega
  have he := Nat.mod_add_div p m
  have hrm := Nat.mod_lt p hm0
  have hq0 := Nat.div_pos (Nat.le_of_lt hmp) hm0
  have hq1 := Nat.div_lt_self (by omega : 0 < p) hm
  have hr : 0 < p%m := by
    by_cases hz : p%m=0
    · have heq : p=m*(p/m) := by omega
      have hd : p ∣ m*(p/m) := ⟨1,by omega⟩
      rcases hp _ _ hd with ha | ha
      · have := Nat.le_of_dvd hm0 ha
        omega
      · have := Nat.le_of_dvd hq0 ha
        omega
    · omega
  have hq : p/m+1 < p := by
    have hmul : 2*(p/m) ≤ m*(p/m) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact balanced_raw_partition p m (p/m) (p%m) hp hm0 hr (by omega) (by omega)
    hq (by rw [Nat.mul_comm]; omega) s hb tiles hlen
    (fun t ht => rawD4_residueCopy m hm0 s t (copies t ht)) hpart
end BalancedResidue


namespace BalancedLTS
open OMA.S_mo_487157
open BalancedResidue

private def natOf (z : Cell) : Point := (z.1.toNat,z.2.toNat)
private def intOf (r : Point) : Cell := ((r.1:Int),(r.2:Int))

private theorem int_nat (z : Cell) (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) : intOf (natOf z)=z := by
  exact Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h2)

private theorem nat_int (r : Point) : natOf (intOf r)=r := by
  apply Prod.ext <;> dsimp [natOf,intOf] <;> omega

private def orientP (sw : Bool) (r : Point) : Point := if sw then (r.2,r.1) else r
private def orientC (sw : Bool) (z : Cell) : Cell := if sw then (z.2,z.1) else z

private theorem orientP_inv (sw : Bool) (r : Point) : orientP sw (orientP sw r)=r := by
  cases sw <;> cases r <;> rfl

private theorem orient_int (sw : Bool) (r : Point) :
    intOf (orientP sw r)=orientC sw (intOf r) := by cases sw <;> rfl

private theorem orientC_inv (sw : Bool) (z : Cell) : orientC sw (orientC sw z)=z := by
  cases sw <;> cases z <;> rfl

private theorem map_nd {α β : Type} (f : α→β) (ls : List α) (hnd : ls.Nodup)
    (hinj : ∀ t∈ls, ∀ s∈ls, f t=f s → t=s) : (ls.map f).Nodup := by
  induction ls with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.nodup_cons]
    have hnd' := List.nodup_cons.mp hnd
    constructor
    · intro h
      obtain ⟨s,hs,he⟩ := List.mem_map.mp h
      have heq := hinj t (by simp) s (by simp [hs]) he.symm
      exact hnd'.1 (heq.symm ▸ hs)
    · exact ih hnd'.2 (fun p hp q hq => hinj p (by simp [hp]) q (by simp [hq]))

private theorem count_nd {α : Type} [DecidableEq α] (ls : List α)
    (hnd : ls.Nodup) (x : α) : ls.count x = if x∈ls then 1 else 0 := by
  induction ls with
  | nil => simp
  | cons t ts ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases he : t=x
    · subst t
      simp [hnd'.1,List.count_eq_zero_of_not_mem]
    · rw [List.count_cons_of_ne he,ih hnd'.2]
      simp [List.mem_cons,Ne.symm he]

private theorem nodup_perm {α : Type} [DecidableEq α] (ls rs : List α)
    (hl : ls.Nodup) (hr : rs.Nodup) (hm : ∀ x, x∈ls ↔ x∈rs) : ls.Perm rs := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_nd ls hl x,count_nd rs hr x]
  simp [hm]

private theorem nd_flat {α β : Type} (f : α→List β) (s : List α)
    (nd : s.Nodup) (hs : ∀ i∈s, (f i).Nodup)
    (sep : ∀ i∈s, ∀ j∈s, i≠j → ∀ x∈f i, x∉f j) : (s.flatMap f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_flatMap]
  refine ⟨hs,?_⟩
  induction s with
  | nil => simp
  | cons i s ih =>
    have hnd := List.pairwise_cons.mp nd
    rw [List.pairwise_cons]
    refine ⟨?_,ih hnd.2 (fun j hj=>hs j (by simp [hj])) ?_⟩
    · intro j hj x hx y hy he
      subst y
      exact sep i (by simp) j (by simp [hj]) (hnd.1 j hj) x hx hy
    · intro j hj k hk hne x hx
      exact sep j (by simp [hj]) k (by simp [hk]) hne x hx

private theorem flat_perm {α β : Type} (ids : List α) (f g : α→List β)
    (h : ∀ i∈ids, (f i).Perm (g i)) : (ids.flatMap f).Perm (ids.flatMap g) := by
  induction ids with
  | nil => exact List.Perm.refl _
  | cons i ids ih =>
    simp only [List.flatMap_cons]
    exact (h i (by simp)).append (ih (fun j hj=>h j (by simp [hj])))

private theorem cart_nd (p : Nat) : (cart (List.range p) (List.range p)).Nodup := by
  unfold cart List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x hx
    exact map_nd _ _ List.nodup_range (by intro a ha b hb he; exact congrArg Prod.snd he)
  · apply List.Pairwise.imp (R:=fun x y : Nat => x≠y) _ List.nodup_range
    intro x y ne a ha b hb he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst he)

private theorem cart_mem (p : Nat) (r : Point) :
    r∈cart (List.range p) (List.range p) ↔ r.1 < p ∧ r.2 < p := by
  rcases r with ⟨x,y⟩
  unfold cart
  constructor
  · intro h
    obtain ⟨u,hu,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hr
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change u=x at h1
    change v=y at h2
    subst u
    subst v
    exact ⟨List.mem_range.mp hu,List.mem_range.mp hv⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr h.1,List.mem_map.mpr ⟨y,List.mem_range.mpr h.2,rfl⟩⟩

private theorem count_filter_card (F : Finset Cell) (q : Cell→Nat) (j : Nat) :
    F.toList.countP (fun z => q z == j) =
      (F.filter (fun z => q z=j)).card := by
  classical
  let L := F.toList.filter (fun z => q z == j)
  have hnd : L.Nodup := (Finset.nodup_toList F).filter _
  have he : L.toFinset=F.filter (fun z => q z=j) := by
    ext z
    simp [L]
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup hnd] at hc
  rw [List.countP_eq_length_filter]
  exact hc

private theorem col_count (F : Finset Cell) (m j : Nat) :
    col (residues m (F.toList.map natOf)) j =
      (F.filter (fun z => z.1.toNat % m=j)).card := by
  unfold col residues
  simp only [List.countP_map,Function.comp_def]
  exact count_filter_card F (fun z => z.1.toNat % m) j

private theorem row_count (F : Finset Cell) (m j : Nat) :
    row (residues m (F.toList.map natOf)) j =
      (F.filter (fun z => z.2.toNat % m=j)).card := by
  unfold row residues
  simp only [List.countP_map,Function.comp_def]
  exact count_filter_card F (fun z => z.2.toNat % m) j

private theorem rawAxis_signed (sx tx : Int) (hs : sx=1 ∨ sx= -1) (x : Nat) :
    rawAxis (decide (sx= -1)) tx x=tx+sx*(x:Int) := by
  rcases hs with rfl|rfl <;> simp [rawAxis] <;> omega

private def rawPair (nx ny : Bool) (tx ty : Int) (r : Point) : Cell :=
  (rawAxis nx tx r.1,rawAxis ny ty r.2)

private theorem rawMap_nd (nx ny : Bool) (tx ty : Int) (s : List Point)
    (nd : s.Nodup) (hn : NonnegativeMap nx ny tx ty s) :
    (rawMap nx ny tx ty s).Nodup := by
  apply map_nd _ _ nd
  intro r hr u hu he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have hnr := hn r hr
  have hnu := hn u hu
  change (rawAxis nx tx r.1).toNat=(rawAxis nx tx u.1).toNat at h1
  change (rawAxis ny ty r.2).toNat=(rawAxis ny ty u.2).toNat at h2
  apply Prod.ext
  · cases nx <;> simp [rawAxis] at h1 hnr hnu <;> omega
  · cases ny <;> simp [rawAxis] at h2 hnr hnu <;> omega

theorem exclude (p : Nat) (tiles : Fin p → Finset Cell) (hp : p.Prime)
    (hcong : ∀ i j, Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hboard : ∀ z : Cell, (∃ i, z∈tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p:Int) ∧ 0 ≤ z.2 ∧ z.2 < (p:Int))
    (root : Fin p) (m : Nat) (hm : 1 < m) (hmp : m < p)
    (hbal : ∀ j : Nat, j < m →
      p/m ≤ ((tiles root).filter (fun z => z.1.toNat % m=j)).card ∧
      ((tiles root).filter (fun z => z.1.toNat % m=j)).card ≤ p/m+1 ∧
      p/m ≤ ((tiles root).filter (fun z => z.2.toNat % m=j)).card ∧
      ((tiles root).filter (fun z => z.2.toNat % m=j)).card ≤ p/m+1) : False := by
  classical
  let cells (i : Fin p) := (tiles i).toList.map natOf
  let s := cells root
  let ids := List.finRange p
  have boardMem (i : Fin p) (z : Cell) (hz : z∈tiles i) :=
    (hboard z).mp ⟨i,hz⟩
  have natBack (i : Fin p) (z : Cell) (hz : z∈tiles i) :
      intOf (natOf z)=z := int_nat z (boardMem i z hz).1 (boardMem i z hz).2.2.1
  have cellMem (i : Fin p) (r : Point) : r∈cells i ↔ intOf r∈tiles i := by
    constructor
    · intro hr
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
      have h : z∈tiles i := by simpa using hz
      rwa [natBack i z h]
    · intro hr
      exact List.mem_map.mpr ⟨intOf r,by simpa using hr,nat_int r⟩
  have cellsND (i : Fin p) : (cells i).Nodup := by
    apply map_nd natOf _ (Finset.nodup_toList _)
    intro z hz u hu he
    have hz' : z∈tiles i := by simpa using hz
    have hu' : u∈tiles i := by simpa using hu
    have hh := congrArg intOf he
    rwa [natBack i z hz',natBack i u hu'] at hh
  have bal : Balanced m (p/m) (residues m s) := by
    intro j hj
    change p/m ≤ col (residues m ((tiles root).toList.map natOf)) j ∧
      col (residues m ((tiles root).toList.map natOf)) j ≤ p/m+1 ∧
      p/m ≤ row (residues m ((tiles root).toList.map natOf)) j ∧
      row (residues m ((tiles root).toList.map natOf)) j ≤ p/m+1
    rw [col_count,row_count]
    exact hbal j hj
  have part : (ids.flatMap cells).Perm (cart (List.range p) (List.range p)) := by
    refine nodup_perm _ _ ?_ (cart_nd p) ?_
    · apply nd_flat cells ids (List.nodup_finRange _)
      · intro i hi; exact cellsND i
      · intro i hi j hj ne r hr hr'
        exact Finset.disjoint_left.mp (hdisj i j ne) ((cellMem i r).mp hr) ((cellMem j r).mp hr')
    · intro r
      rw [cart_mem]
      constructor
      · intro hr
        obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hr
        have hB := boardMem i (intOf r) ((cellMem i r).mp h)
        dsimp [intOf] at hB
        omega
      · intro hr
        obtain ⟨i,hi⟩ := (hboard (intOf r)).mpr (by dsimp [intOf]; omega)
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,(cellMem i r).mpr hi⟩
  have chooseCopies (j : Fin p) : ∃ t : List Point, t.Perm (cells j) ∧ RawD4Copy s t := by
    obtain ⟨sh,sx,sy,sw,hsx,hsy,hmem⟩ := hcong root j
    let nx := decide (sx= -1)
    let ny := decide (sy= -1)
    let base := s.map (orientP sw)
    let t := rawMap nx ny sh.1 sh.2 base
    have baseMem (r : Point) : r∈base ↔ intOf (orientP sw r)∈tiles root := by
      constructor
      · intro hr
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
        rw [orientP_inv]
        exact (cellMem root z).mp hz
      · intro hr
        exact List.mem_map.mpr ⟨orientP sw r,(cellMem root _).mpr hr,orientP_inv sw r⟩
    have baseND : base.Nodup :=
      map_nd _ _ (cellsND root) (by
        intro a ha b hb he
        have hh := congrArg (orientP sw) he
        rwa [orientP_inv,orientP_inv] at hh)
    have imageEq (r : Point) :
        rawPair nx ny sh.1 sh.2 r=(sh.1+sx*(intOf r).1,sh.2+sy*(intOf r).2) := by
      apply Prod.ext
      · exact rawAxis_signed sx sh.1 hsx r.1
      · exact rawAxis_signed sy sh.2 hsy r.2
    have rawIn (r : Point) (hr : r∈base) : rawPair nx ny sh.1 sh.2 r∈tiles j := by
      apply (hmem _).mpr
      refine ⟨intOf (orientP sw r),(baseMem r).mp hr,?_⟩
      have he : orientC sw (intOf (orientP sw r))=intOf r := by
        rw [← orient_int,orientP_inv]
      change rawPair nx ny sh.1 sh.2 r =
        (sh.1+sx*(orientC sw (intOf (orientP sw r))).1,sh.2+sy*(orientC sw (intOf (orientP sw r))).2)
      rw [he]
      exact imageEq r
    have nn : NonnegativeMap nx ny sh.1 sh.2 base := by
      intro r hr
      have h := boardMem j _ (rawIn r hr)
      exact ⟨h.1,h.2.2.1⟩
    refine ⟨t,nodup_perm _ _ (rawMap_nd _ _ _ _ _ baseND nn) (cellsND j) (by
      intro r
      rw [cellMem]
      constructor
      · intro hr
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        change intOf (natOf (rawPair nx ny sh.1 sh.2 u))∈tiles j
        rw [int_nat _ (nn u hu).1 (nn u hu).2]
        exact rawIn u hu
      · intro hr
        obtain ⟨z,hz,he⟩ := (hmem (intOf r)).mp hr
        let u := orientP sw (natOf z)
        have hu : u∈base := List.mem_map.mpr ⟨natOf z,(cellMem root _).mpr (by rwa [natBack root z hz]),rfl⟩
        have huo : intOf u=orientC sw z := by
          rw [show intOf u=orientC sw (intOf (natOf z)) from orient_int sw _,
            natBack root z hz]
        have heq : rawPair nx ny sh.1 sh.2 u=intOf r := by
          rw [imageEq,huo]
          exact he.symm
        apply List.mem_map.mpr
        refine ⟨u,hu,?_⟩
        change natOf (rawPair nx ny sh.1 sh.2 u)=r
        rw [heq,nat_int]),?_⟩
    refine ⟨nx,ny,sh.1,sh.2,?_⟩
    cases hs : sw
    · have hb : base=s := by
        change List.map (orientP sw) s=s
        rw [hs]
        change List.map id s=s
        simp
      left
      rw [hb] at nn
      exact ⟨nn,by simp [t,hb]⟩
    · have hb : base=swap s := by simp [base,orientP,hs,swap]
      right
      rw [hb] at nn
      exact ⟨nn,by simp [t,hb]⟩
  let ordered : Fin p→List Point := fun i=>Classical.choose (chooseCopies i)
  have hO (i : Fin p) := Classical.choose_spec (chooseCopies i)
  have hPart : ((ids.map ordered).flatMap id).Perm (cart (List.range p) (List.range p)) := by
    have h := (flat_perm ids ordered cells (fun i _=>(hO i).1)).trans part
    simpa [List.flatMap_map,Function.comp_def] using h
  exact balanced_d4_partition p m (fun a b h => hp.dvd_mul.mp h) hm hmp s bal
    (ids.map ordered) (by simp [ids]) (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact (hO i).2) hPart

end BalancedLTS

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p tiles hp hp5 ht hc hd hb h
  obtain ⟨i,m,hm,hmp,hb'⟩ := h
  exact BalancedLTS.exclude p tiles hp hc hd hb i m hm hmp hb'
