import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1_H4_R1

namespace RowParity
abbrev Cell := Nat × Nat
def hits (p : α → Bool) : List α → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + hits p l

theorem hits_append (p : α → Bool) (a b : List α) :
    hits p (a ++ b) = hits p a + hits p b := by
  induction a with
  | nil => simp [hits]
  | cons x xs ih => simp [hits,ih,Nat.add_assoc]

theorem hits_map (p : β → Bool) (f : α → β) (l : List α) :
    hits p (l.map f) = hits (fun a => p (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]

theorem hits_perm (p : α → Bool) {a b : List α} (h : a.Perm b) :
    hits p a = hits p b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [hits,ih]
  | swap x y l => simp only [hits]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem hits_complement (p : α → Bool) (l : List α) :
    hits p l + hits (fun a => !(p a)) l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [hits,h] <;> omega

def ev (x : Nat) : Bool := decide (x % 2 = 0)
def evenRow (c : Cell) : Bool := ev c.2
def oddRow (c : Cell) : Bool := !(evenRow c)
def defect (r : Nat) (c : Cell) : Bool := decide (c.2 % 2 ≠ r % 2)

theorem defect_even (r : Nat) (hr : ev r = true) (l : List Cell) :
    hits (defect r) l = hits oddRow l := by
  have h0 : r % 2 = 0 := by simpa [ev] using hr
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.2 % 2 = 0 <;> simp [hits,defect,oddRow,evenRow,ev,h,h0,ih]

theorem defect_odd (r : Nat) (hr : ev r = false) (l : List Cell) :
    hits (defect r) l = hits evenRow l := by
  have h0 : r % 2 = 1 := by
    simp [ev] at hr
    omega
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.2 % 2 = 0
    · simp [hits,defect,evenRow,ev,h,h0,ih]
    · have h1 : a.2 % 2 = 1 := by omega
      simp [hits,defect,evenRow,ev,h1,h0,ih]

theorem tile_even_hits (n q r : Nat) (l : List Cell)
    (len : l.length = n) (df : hits (defect r) l = q) :
    hits evenRow l = if ev r then n-q else q := by
  cases h : ev r
  · simpa [h,defect_odd r h l] using df
  · rw [defect_even r h l] at df
    have hc := hits_complement evenRow l
    change hits evenRow l + hits oddRow l = l.length at hc
    rw [df,len] at hc
    simp [h]
    omega

theorem range_even_odd (n : Nat) :
    hits ev (List.range n) = hits (fun a => !(ev a)) (List.range n) + n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,hits_append,hits_append]
    by_cases h : n%2=0
    · have hnext : (n+1)%2=1 := by omega
      simp [hits,ev,h,hnext] at *
      omega
    · have h1 : n%2=1 := by omega
      have hnext : (n+1)%2=0 := by omega
      simp [hits,ev,h1,hnext] at *
      omega

def square (n : Nat) : List Cell :=
    (List.range n).flatMap fun x => (List.range n).map fun y => (x,y)

theorem rectangle_even (xs ys : List Nat) :
    hits evenRow (xs.flatMap fun x => ys.map fun y => (x,y)) =
      xs.length * hits ev ys := by
  induction xs with
  | nil => simp [hits]
  | cons a l ih =>
    simp only [List.flatMap_cons,hits_append,hits_map,ih,List.length_cons,Nat.succ_mul]
    change hits ev ys + l.length * hits ev ys =
       l.length * hits ev ys + hits ev ys
    omega

theorem square_even (n : Nat) :
    hits evenRow (square n) = n * hits ev (List.range n) := by
  unfold square
  rw [rectangle_even,List.length_range]

theorem total_even (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (n q : Nat)
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    hits evenRow (tiles.flatMap cells) =
      hits ev (tiles.map ref)*(n-q) +
        hits (fun a => !(ev a)) (tiles.map ref)*q := by
  induction tiles with
  | nil => simp [hits]
  | cons t ts ih =>
    have ht := tile_even_hits n q (ref t) (cells t) (size t (by simp)) (defects t (by simp))
    have hs := ih (fun t ht => size t (by simp [ht])) (fun t ht => defects t (by simp [ht]))
    simp only [List.flatMap_cons,List.map_cons,hits_append,ht,hs,hits]
    cases h : ev (ref t) <;> simp [h,Nat.add_mul] <;> omega

/-- If actual tile rows are represented once each, every tile has n cells
and the same positive number q of cells in rows of opposite parity to its
reference row, an odd square cannot be covered. This is the reference-row
parity contradiction used by the long-width exclusion argument. -/
theorem no_reference_row_tiling (n q : Nat) (odd : n%2=1) (hq : 0<q) (leq : q ≤ n)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (partition : (tiles.flatMap cells).Perm (square n))
    (refs : (tiles.map ref).Perm (List.range n))
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    False := by
  have hs := total_even tiles cells ref n q size defects
  rw [hits_perm _ partition,square_even,hits_perm _ refs,hits_perm _ refs] at hs
  have he := range_even_odd n
  rw [odd] at he
  let E := hits ev (List.range n)
  let O := hits (fun a => !(ev a)) (List.range n)
  change n*E = E*(n-q) + O*q at hs
  change E = O+1 at he
  rw [he,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at hs
  have hsum : n-q+q=n := by omega
  have hx : O*(n-q)+O*q=O*n := by rw [←Nat.mul_add,hsum]
  rw [Nat.mul_comm n O] at hs
  omega

def col (x : Nat) (c : Cell) : Bool := decide (c.1=x)

theorem filter_range_eq (n x : Nat) :
    (List.range n).filter (fun y => decide (y=x)) = if x<n then [x] else [] := by
  induction n with
  | zero => simp [List.range,List.range.loop]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : x < n
    · have ne : n≠x := by omega
      have ht : x < n+1 := by omega
      simp [h,ne,ht]
    · by_cases h2 : x=n
      · subst x
        simp
      · have ht : ¬x<n+1 := by omega
        have ne : n≠x := by omega
        simp [h,ne,ht]

theorem filter_rectangle_col (xs ys : List Nat) (x : Nat) :
    ((xs.flatMap fun a => ys.map fun b => (a,b)).filter (col x)) =
      ((xs.filter fun a => decide (a=x)).flatMap fun a => ys.map fun b => (a,b)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.filter_map,ih]
    by_cases h : a=x
    · have hz : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr (by simp)
      simp [col,Function.comp_def,h,hz]
    · simp [col,Function.comp_def,h]

theorem square_col (n x : Nat) (hx : x<n) :
    (square n).filter (col x) = (List.range n).map fun y => (x,y) := by
  unfold square
  rw [filter_rectangle_col, filter_range_eq]
  simp [hx]

theorem tile_columns (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat) (x : Nat)
    (one : ∀ t ∈ tiles, (cells t).filter (col x) = [(x,ref t)]) :
    (tiles.flatMap cells).filter (col x) = tiles.map fun t => (x,ref t) := by
  induction tiles with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,List.filter_append,one t (by simp),ih (fun a ha => one a (by simp [ha]))]
    rfl

theorem no_common_column_reference_tiling (n q x : Nat) (odd : n%2=1)
    (hx : x<n) (hq : 0<q) (leq : q ≤ n)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (partition : (tiles.flatMap cells).Perm (square n))
    (one : ∀ t ∈ tiles, (cells t).filter (col x) = [(x,ref t)])
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    False := by
  have hp := partition.filter (col x)
  rw [tile_columns tiles cells ref x one,square_col n x hx] at hp
  have hm := hp.map Prod.snd
  simp [List.map_map, Function.comp_def] at hm
  exact no_reference_row_tiling n q odd hq leq tiles cells ref partition hm size defects

theorem flatMap_length_ge (l : List α) (f : α → List β)
    (h : ∀ a ∈ l, 0<(f a).length) :
    l.length  ≤  (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem flatMap_single_length (l : List α) (f : α → List β)
    (h : ∀ a ∈ l, 0<(f a).length)
    (eq : (l.flatMap f).length = l.length) :
    ∀ a ∈ l, (f a).length = 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b (by simp)
    have ht : ∀ a ∈ l, 0<(f a).length := fun a ha => h a (by simp [ha])
    have hge := flatMap_length_ge l f ht
    simp only [List.flatMap_cons,List.length_append,List.length_cons] at eq
    have hb1 : (f b).length=1 := by omega
    have htl : (l.flatMap f).length = l.length := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hb1
    · exact ih ht htl a ha

theorem list_length_one_of_mem (l : List α) (x : α)
    (len : l.length=1) (mem : x∈l) : l=[x] := by
  cases l with
  | nil => simp at len
  | cons a l =>
    simp only [List.length_cons] at len
    have he : l.length=0 := by omega
    have hz := List.length_eq_zero_iff.mp he
    subst l
    have h : x=a := by simpa using mem
    subst x
    rfl

/-- The singleton column and permutation of reference rows are derived
from exact cover and one designated cell in a common column per tile. -/
theorem no_spanning_reference_tiling (n q x : Nat) (odd : n%2=1)
    (hx : x<n) (hq : 0<q) (leq : q ≤ n)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    False := by
  let f := fun t => (cells t).filter (col x)
  have hp := partition.filter (col x)
  rw [List.filter_flatMap,square_col n x hx] at hp
  have hlen := hp.length_eq
  simp only [List.length_map,List.length_range] at hlen
  have hm : ∀ t ∈ tiles, (x,ref t) ∈ f t := by
    intro t ht
    exact List.mem_filter.mpr ⟨spans t ht, by simp [col]⟩
  have hpos : ∀ t ∈ tiles, 0<(f t).length := by
    intro t ht
    have hh := hm t ht
    cases h : f t with
    | nil => simp [h] at hh
    | cons a l => simp
  have he : (tiles.flatMap f).length=tiles.length := by simpa [f,len] using hlen
  have one := flatMap_single_length tiles f hpos he
  apply no_common_column_reference_tiling n q x odd hx hq leq tiles cells ref partition
  · intro t ht
    exact list_length_one_of_mem (f t) (x,ref t) (one t ht) (hm t ht)
  · exact size
  · exact defects

abbrev ICell := Int × Int
def asInt (c : Cell) : ICell := (c.1,c.2)
def idefect (r : Int) (c : ICell) : Bool := decide (c.2 % 2 ≠ r % 2)

structure AxisPlacement where
  flipX : Bool
  flipY : Bool
  tx : Int
  ty : Int

def AxisPlacement.row (p : AxisPlacement) (r : Int) : Int :=
    (if p.flipY then -r else r) + p.ty

def AxisPlacement.act (p : AxisPlacement) (c : ICell) : ICell :=
    ((if p.flipX then -c.1 else c.1) + p.tx, p.row c.2)

theorem idefect_transport (p : AxisPlacement) (r : Int) (c : ICell) :
    idefect (p.row r) (p.act c) = idefect r c := by
  unfold idefect AxisPlacement.act AxisPlacement.row
  simp only
  apply decide_eq_decide.mpr
  cases h : p.flipY <;> simp [h] <;> omega

theorem idefect_nat (r : Nat) (c : Cell) :
    idefect (r : Int) (asInt c) = defect r c := by
  unfold idefect asInt defect
  apply decide_eq_decide.mpr
  omega

/-- Axis-preserving congruent copies with a common column and matching
reference rows cannot exactly cover an odd square if some prototype
cell has opposite row parity. The defect count and each copy's size
are derived from actual congruence. -/
theorem no_axis_spanning_tiling (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (r : Int) (size : proto.length=n)
    (defectPos : 0<hits (idefect r) proto)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (refs : ∀ t ∈ tiles, (ref t : Int) = (place t).row r)
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  let q := hits (idefect r) proto
  have hcomp := hits_complement (idefect r) proto
  have hq : q ≤ n := by rw [size] at hcomp; dsimp [q]; omega
  apply no_spanning_reference_tiling n q x odd hx defectPos hq tiles cells ref len partition spans
  · intro t ht
    have hp := (copies t ht).length_eq
    simpa [size] using hp
  · intro t ht
    have hp := hits_perm (idefect (ref t : Int)) (copies t ht)
    rw [hits_map,hits_map] at hp
    have h1 : (fun a => idefect (ref t : Int) (asInt a)) = defect (ref t) := by
      funext a
      exact idefect_nat _ _
    rw [h1,refs t ht] at hp
    have h2 : (fun a => idefect ((place t).row r) ((place t).act a)) = idefect r := by
      funext a
      exact idefect_transport _ _ _
    rw [h2] at hp
    exact hp

theorem hits_pos_mem (p : α → Bool) (l : List α) (a : α)
    (ha : a∈l) (pa : p a=true) : 0<hits p l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [hits,pa] <;> omega
    · have hp := ih ha
      simp only [hits]
      omega

theorem vertical_edge_defect (proto : List ICell) (r : Int)
    (a b : ICell) (ha : a ∈ proto) (hb : b ∈ proto)
    (h : b.2=a.2+1) : 0<hits (idefect r) proto := by
  by_cases he : a.2%2=r%2
  · have hne : b.2%2≠r%2 := by omega
    exact hits_pos_mem _ _ b hb (by simp [idefect,hne])
  · exact hits_pos_mem _ _ a ha (by simp [idefect,he])

theorem no_axis_spanning_vertical_edge (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (r : Int) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (refs : ∀ t ∈ tiles, (ref t : Int) = (place t).row r)
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False :=
  no_axis_spanning_tiling n x odd hx proto r size (vertical_edge_defect proto r a b ha hb adj)
    tiles cells ref place len partition spans refs copies

def rowHit (r : Int) (c : ICell) : Bool := decide (c.2=r)

theorem distinct_row_hits (l : List ICell) (a b : Int) (hne : a≠b) :
    hits (rowHit a) l + hits (rowHit b) l  ≤  l.length := by
  induction l with
  | nil => simp [hits]
  | cons c l ih =>
    by_cases ha : c.2=a <;> by_cases hb : c.2=b
    · omega
    all_goals simp [hits,rowHit,ha,hb,hne,Ne.symm hne]; omega

theorem large_row_unique (l : List ICell) (a b : Int)
    (ha : l.length < 2*hits (rowHit a) l)
    (hb : l.length < 2*hits (rowHit b) l) : a=b := by
  by_cases h : a=b
  · exact h
  · have hs := distinct_row_hits l a b h
    omega

theorem rowHit_transport (p : AxisPlacement) (r : Int) (c : ICell) :
    rowHit (p.row r) (p.act c) = rowHit r c := by
  unfold rowHit AxisPlacement.act AxisPlacement.row
  simp only
  apply decide_eq_decide.mpr
  cases h : p.flipY <;> simp [h] <;> omega

theorem no_axis_large_row_tiling (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (r : Int) (size : proto.length=n)
    (large : n<2*hits (rowHit r) proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (larges : ∀ t ∈ tiles, n<2*hits (rowHit (ref t : Int)) ((cells t).map asInt))
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  apply no_axis_spanning_vertical_edge n x odd hx proto r size a b ha hb adj
    tiles cells ref place len partition spans
  · intro t ht
    have hv := (copies t ht).length_eq
    simp only [List.length_map,size] at hv
    apply large_row_unique ((cells t).map asInt)
    · simpa [hv] using larges t ht
    · have hp := hits_perm (rowHit ((place t).row r)) (copies t ht)
      conv at hp => rhs; rw [hits_map]
      have he : (fun a => rowHit ((place t).row r) ((place t).act a)) = rowHit r := by
        funext a
        exact rowHit_transport _ _ _
      rw [he] at hp
      simpa [hv,hp] using large
  · exact copies

end RowParity

namespace AxisForce
abbrev Cell := Nat × Nat

def hits (p : α → Bool) : List α → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + hits p l
theorem hits_append (p : α → Bool) (l r : List α) :
    hits p (l ++ r) = hits p l + hits p r := by
  induction l with
  | nil => simp [hits]
  | cons a l ih => simp [hits,ih,Nat.add_assoc]
theorem hits_map (p : β → Bool) (f : α → β) (l : List α) :
    hits p (l.map f) = hits (fun a => p (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]
theorem hits_perm (p : α → Bool) {a b : List α} (h : a.Perm b) :
    hits p a = hits p b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [hits,ih]
  | swap x y l => simp only [hits]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
theorem hits_congr (p q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a=q a) : hits p l=hits q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp [hits,ha,hl]
theorem hits_true (l : List α) : hits (fun _ => true) l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]; omega
theorem hits_false (l : List α) : hits (fun _ => false) l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]
def eqAt (x : Nat) (y : Nat) := decide (y=x)
def colCount (x : Nat) (l : List Cell) := hits (fun a => eqAt x a.1) l
def colSum (xs : List Nat) : Nat → Nat
  | 0 => 0
  | a+1 => colSum xs a + hits (eqAt a) xs
theorem colSum_nil (a : Nat) : colSum [] a=0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [colSum,hits,ih]
theorem colSum_cons (x : Nat) (xs : List Nat) (a : Nat) :
    colSum (x::xs) a = colSum xs a + if x<a then 1 else 0 := by
  induction a with
  | zero => simp [colSum]
  | succ a ih =>
    simp only [colSum,hits,ih,eqAt,decide_eq_true_eq]
    split <;> split <;> split <;> omega
theorem colSum_length (xs : List Nat) (a : Nat) (h : ∀ x∈xs, x<a) :
    colSum xs a=xs.length := by
  induction xs with
  | nil => simp [colSum_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [colSum_cons,hx,ht]

def extra (xs : List Nat) (a : Nat) := (List.range a).filter fun c => decide (1<hits (eqAt c) xs)
theorem extra_bound (xs : List Nat) (a : Nat) (h : ∀ x<a, 0<hits (eqAt x) xs) :
    a+(extra xs a).length  ≤  colSum xs a := by
  induction a with
  | zero => simp [extra,List.range,List.range.loop,colSum]
  | succ a ih =>
    have ht := ih (fun x hx => h x (by omega))
    have ha := h a (by omega)
    unfold extra at *
    rw [List.range_succ,List.filter_append,List.length_append,colSum]
    by_cases hc : 1<hits (eqAt a) xs <;> simp [hc] <;> omega

def bad (a k : Nat) (es : List Nat) : List Nat :=
    (List.range (k+1)).flatMap fun d => es.map (fun c => d+c) ++ es.map (fun c => d+(a-1-c))
theorem bad_length_aux (a : Nat) (ds es : List Nat) :
    (ds.flatMap fun d => es.map (fun c => d+c) ++ es.map (fun c => d+(a-1-c))).length =
    ds.length*(2*es.length) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega
theorem bad_length (a k : Nat) (es : List Nat) :
    (bad a k es).length=(k+1)*(2*es.length) := by
  unfold bad
  rw [bad_length_aux,List.length_range]

theorem cover_length (good bad : List Nat) (nd : good.Nodup)
    (cover : ∀ x∈good, x∈bad) : good.length ≤ bad.length := by
  induction good generalizing bad with
  | nil => simp
  | cons x xs ih =>
    have hx := cover x (by simp)
    obtain ⟨l,r,he⟩ := List.append_of_mem hx
    subst bad
    have ndx := List.nodup_cons.mp nd
    have hc : ∀ y∈xs, y∈l++r := by
      intro y hy
      have hm := cover y (by simp [hy])
      have hne : y≠x := by intro hh; subst y; exact ndx.1 hy
      simpa [hne] using hm
    have hi := ih (l++r) ndx.2 hc
    simp only [List.length_append,List.length_cons] at *
    omega

theorem nodup_shift (l : List Nat) (d : Nat) (nd : l.Nodup) :
    (l.map fun x => d+x).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hh : y=x := by simp only at he; omega
      subst y
      exact hn.1 hy
    · exact ih hn.2

theorem safe_col (n k : Nat) (hk : 2*k*k+6*k<n) (b : List Nat)
    (hb : b.length ≤ (k+1)*(2*k)) :
    ∃ x, 2*k ≤ x ∧ x<n-2*k ∧ x∉b := by
  let good := (List.range (n-4*k)).map fun j => 2*k+j
  have hnd : good.Nodup := nodup_shift _ _ List.nodup_range
  classical
  by_cases hc : ∃ x∈good, x∉b
  · obtain ⟨x,hx,hb⟩ := hc
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
    subst x
    have hj' := List.mem_range.mp hj
    exact ⟨2*k+j,by omega,by omega,hb⟩
  · have hcover : ∀ x∈good, x∈b := by
      intro x hx
      by_cases hm : x∈b
      · exact hm
      · exact False.elim (hc ⟨x,hx,hm⟩)
    have hlen := cover_length good b hnd hcover
    simp [good] at hlen
    have he : (k+1)*(2*k)=2*k*k+2*k := by
      rw [Nat.add_mul,Nat.one_mul]
      simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    omega

theorem from_extra_bad (a k d c : Nat) (es : List Nat)
    (hd : d ≤ k) (hc : c∈es) (flip : Bool) :
    d+(if flip then a-1-c else c) ∈ bad a k es := by
  unfold bad
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr (by omega),?_⟩
  cases flip
  · apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨c,hc,rfl⟩

def shiftX (a d : Nat) (flip : Bool) (c : Nat) : Nat :=
    d+(if flip then a-1-c else c)

theorem col_transport (xs : List Nat) (a d x : Nat) (flip : Bool)
    (bounded : ∀ y∈xs, y<a) (lo : d ≤ x) (hi : x-d<a) :
    hits (eqAt x) (xs.map (shiftX a d flip)) =
      hits (eqAt (if flip then a-1-(x-d) else x-d)) xs := by
  rw [hits_map]
  apply hits_congr
  intro y hy
  have hh := bounded y hy
  unfold eqAt shiftX
  apply decide_eq_decide.mpr
  cases flip <;> simp <;> omega

theorem square_col_count (n x : Nat) (hx : x<n) :
    colCount x ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)) = n := by
  have hr : hits (eqAt x) (List.range n) = if x<n then 1 else 0 := by
    clear hx
    induction n with
    | zero => simp [List.range,List.range.loop,hits]
    | succ n ih =>
      rw [List.range_succ,hits_append,ih]
      simp only [hits,eqAt,decide_eq_true_eq,Nat.add_zero]
      split <;> split <;> split <;> omega
  have ha (xs ys : List Nat) :
      colCount x (xs.flatMap fun a => ys.map fun b => (a,b)) =
      hits (eqAt x) xs * ys.length := by
    induction xs with
    | nil => simp [colCount,hits]
    | cons a xs ih =>
      unfold colCount at *
      rw [List.flatMap_cons,hits_append,hits_map,ih]
      by_cases h : a=x
      · simp [eqAt,h,hits,hits_true,Nat.add_mul]
      · simp [eqAt,h,hits,hits_false]
  rw [ha,hr,List.length_range]
  simp [hx]

theorem total_col_count (ts : List τ) (cells : τ → List Cell) (orient : τ→Bool)
    (x : Nat) (h : ∀ t∈ts, colCount x (cells t) = if orient t then 1 else 0) :
    colCount x (ts.flatMap cells)=hits orient ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold colCount at *
    rw [List.flatMap_cons,hits_append,h t (by simp),ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem hits_le_length (p : α→Bool) (l : List α) : hits p l ≤ l.length := by
  induction l with
  | nil => simp [hits]
  | cons a l ih =>
    simp only [hits,List.length_cons]
    split <;> omega
theorem hits_all (p : α→Bool) (l : List α) (h : hits p l=l.length) :
    ∀ a∈l, p a=true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := hits_le_length p l
    cases he : p b
    · simp [hits,he] at h
      omega
    · have ht : hits p l=l.length := by simp [hits,he] at h; omega
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact he
      · exact ih ht a ha

/-- Counting bridge for long-width tilings. Actual square partition,
prototype's horizontal profile of n cells spanning every column of width n-k,
each horizontal copy's reflected/shifted profile, and all other copies
confined outside the central n-4k columns imply that every copy is horizontal.
The geometric crossing lemma is the separate step guaranteeing confinement. -/
theorem force_horizontal (n k : Nat) (hk : 2*k*k+6*k<n)
    (xs : List Nat) (xlen : xs.length=n)
    (bounded : ∀ y∈xs, y<n-k)
    (span : ∀ y<n-k, 0<hits (eqAt y) xs)
    (ts : List τ) (cells : τ → List Cell) (orient : τ→Bool)
    (offset : τ→Nat) (flip : τ→Bool)
    (len : ts.length=n)
    (partition : (ts.flatMap cells).Perm
      ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)))
    (hor : ∀ t∈ts, orient t=true →
      offset t ≤ k ∧ ((cells t).map Prod.fst).Perm
        (xs.map (shiftX (n-k) (offset t) (flip t))))
    (vert : ∀ t∈ts, orient t=false →
      ∀ c∈cells t, c.1<2*k ∨ n-2*k ≤ c.1) :
    ∀ t∈ts, orient t=true := by
  let a := n-k
  let es := extra xs a
  have eBound : es.length ≤ k := by
    have he := extra_bound xs a span
    rw [colSum_length xs a bounded,xlen] at he
    dsimp [es,a] at *
    omega
  let b := bad a k es
  have hbad : b.length ≤ (k+1)*(2*k) := by
    change (bad a k es).length ≤ _
    rw [bad_length]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 eBound)
  obtain ⟨x,xlo,xhi,xsafe⟩ := safe_col n k hk b hbad
  have hx : x<n := by omega
  have hcol : ∀ t∈ts, colCount x (cells t) = if orient t then 1 else 0 := by
    intro t ht
    cases ho : orient t
    · have hv := vert t ht ho
      unfold colCount
      rw [hits_congr _ (fun _ => false) _]
      · simp [ho,hits_false]
      · intro c hc
        have h := hv c hc
        have hne : c.1≠x := by omega
        simp [eqAt,hne]
    · obtain ⟨hd,hperm⟩ := hor t ht ho
      have hlo : offset t ≤ x := by omega
      have hhi : x-offset t<a := by dsimp [a]; omega
      let c := if flip t then a-1-(x-offset t) else x-offset t
      have hc : c<a := by dsimp [c,a] at *; split <;> omega
      have hpc := hits_perm (eqAt x) hperm
      rw [hits_map,col_transport xs a (offset t) x (flip t) bounded hlo hhi] at hpc
      change colCount x (cells t) = hits (eqAt c) xs at hpc
      have hpos := span c hc
      have hle : hits (eqAt c) xs ≤ 1 := by
        by_cases h : 1<hits (eqAt c) xs
        · have hem : c∈es := by
            apply List.mem_filter.mpr
            exact ⟨List.mem_range.mpr hc,by simpa using h⟩
          have hb := from_extra_bad a k (offset t) c es hd hem (flip t)
          have he : offset t+(if flip t then a-1-c else c)=x := by
            dsimp [c,a] at *
            cases hf : flip t <;> simp [hf] <;> omega
          rw [he] at hb
          exact False.elim (xsafe hb)
        · omega
      simp [ho]
      omega
  have he := total_col_count ts cells orient x hcol
  have hp := hits_perm (fun c : Cell => eqAt x c.1) partition
  change colCount x (ts.flatMap cells) =
    colCount x ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)) at hp
  rw [square_col_count n x hx,he] at hp
  exact hits_all orient ts (by rw [hp,len])

theorem hits_positive_member (p : α→Bool) (l : List α) (h : 0<hits p l) :
    ∃ a∈l, p a=true := by
  induction l with
  | nil => simp [hits] at h
  | cons a l ih =>
    by_cases ha : p a=true
    · exact ⟨a,by simp,ha⟩
    · have ht : 0<hits p l := by
        have hf : p a=false := by cases he : p a <;> simp_all
        simpa [hits,hf] using h
      obtain ⟨b,hb,pb⟩ := ih ht
      exact ⟨b,by simp [hb],pb⟩

theorem board_bounds (n : Nat) (c : Cell)
    (hc : c∈(List.range n).flatMap fun a => (List.range n).map fun b => (a,b)) :
    c.1<n ∧ c.2<n := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,hy2,rfl⟩ := List.mem_map.mp hy
  exact ⟨List.mem_range.mp hx,List.mem_range.mp hy2⟩

/-- The horizontal offset bound is derived from actual coverage, and the
vertical central-column avoidance is derived from its short width and a
cell touching one of the outer k columns. Only the topological fact that
every vertical copy can be chosen to touch those strips remains external. -/
theorem force_horizontal_near_edge (n k : Nat) (hk : 2*k*k+6*k<n)
    (xs : List Nat) (xlen : xs.length=n)
    (bounded : ∀ y∈xs, y<n-k)
    (span : ∀ y<n-k, 0<hits (eqAt y) xs)
    (ts : List τ) (cells : τ → List Cell) (orient : τ→Bool)
    (offset : τ→Nat) (flip : τ→Bool)
    (len : ts.length=n)
    (partition : (ts.flatMap cells).Perm
      ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)))
    (hor : ∀ t∈ts, orient t=true →
      ((cells t).map Prod.fst).Perm (xs.map (shiftX (n-k) (offset t) (flip t))))
    (vertWidth : ∀ t∈ts, orient t=false →
      ∀ c∈cells t, ∀ e∈cells t, c.1 ≤ e.1+k)
    (vertEdge : ∀ t∈ts, orient t=false →
      ∃ e∈cells t, e.1<k ∨ n-k ≤ e.1) :
    ∀ t∈ts, orient t=true := by
  apply force_horizontal n k hk xs xlen bounded span ts cells orient offset flip len partition
  · intro t ht ho
    have hp := hor t ht ho
    let a := n-k
    let c := if flip t then 0 else a-1
    have hc : c<a := by dsimp [c,a]; split <;> omega
    obtain ⟨y,hy,he⟩ := hits_positive_member _ _ (span c hc)
    have hey : y=c := by simpa [eqAt] using he
    subst y
    have hm : shiftX a (offset t) (flip t) c ∈ xs.map (shiftX a (offset t) (flip t)) :=
      List.mem_map.mpr ⟨c,hy,rfl⟩
    have hm2 := hp.mem_iff.mpr hm
    obtain ⟨z,hz,hz1⟩ := List.mem_map.mp hm2
    have hb := board_bounds n z (partition.mem_iff.mp (List.mem_flatMap.mpr ⟨t,ht,hz⟩))
    have hmax : shiftX a (offset t) (flip t) c = offset t+a-1 := by
      unfold shiftX
      dsimp [c]
      cases hf : flip t <;> simp [hf] <;> omega
    have hoff : offset t ≤ k := by dsimp [a] at *; omega
    exact ⟨hoff,hp⟩
  · intro t ht ho c hc
    obtain ⟨e,he,hside⟩ := vertEdge t ht ho
    have h1 := vertWidth t ht ho c hc e he
    have h2 := vertWidth t ht ho e he c hc
    omega

end AxisForce

namespace GridCrossing
abbrev P := Int × Int

def Adj (a b : P) : Prop :=
  (a.1+1=b.1 ∧ a.2=b.2) ∨ (b.1+1=a.1 ∧ a.2=b.2) ∨
  (a.1=b.1 ∧ a.2+1=b.2) ∨ (a.1=b.1 ∧ b.2+1=a.2)

inductive Walk : P → List P → P → Prop
  | nil (a : P) : Walk a [] a
  | cons {a b z : P} {l : List P} : Adj a b → Walk b l z → Walk a (b::l) z

def edgeSum (f : P→P→Nat) (a : P) : List P→Nat
  | [] => 0
  | b::l => f a b + edgeSum f b l

def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def cut (x : Int) (a : P) : Prop := a.1 ≤ x
def region (x y : Int) (a : P) : Prop := a.1=x ∧ a.2<y
def crossX (x : Int) (a b : P) : Nat :=
  ind ((a.1 ≤ x ∧ x<b.1) ∨ (b.1 ≤ x ∧ x<a.1))
def ray (x y : Int) (a b : P) : Nat :=
  ind (((a.1 ≤ x ∧ x<b.1) ∨ (b.1 ≤ x ∧ x<a.1)) ∧ a.2<y)
def crossRegion (x y : Int) (a b : P) : Nat :=
  ind (((a.1=x ∧ a.2<y) ∧ ¬(b.1=x ∧ b.2<y)) ∨
       ((b.1=x ∧ b.2<y) ∧ ¬(a.1=x ∧ a.2<y)))

theorem walkParity (p : P→Bool) {a l z} (w : Walk a l z) :
    edgeSum (fun u v => ind (p u≠p v)) a l %2=ind (p a≠p z) := by
  induction w with
  | nil a => simp [edgeSum,ind]
  | @cons a b z l h w ih =>
    simp only [edgeSum]
    cases ha : p a <;> cases hb : p b <;> cases hz : p z <;>
      simp [ind,ha,hb,hz] at * <;> omega

theorem edgeSum_congr {a l z} (w : Walk a l z) (f g : P→P→Nat)
    (h : ∀ u∈a::l, ∀ v∈a::l, Adj u v → f u v=g u v) :
    edgeSum f a l=edgeSum g a l := by
  induction w with
  | nil => rfl
  | @cons a b z l ha w ih =>
    have he := h a (by simp) b (by simp) ha
    have hl := ih (fun u hu v hv hadj => h u (by simp [hu]) v (by simp [hv]) hadj)
    simp [edgeSum,he,hl]

theorem edgeSum_pair_mod {a l z} (w : Walk a l z) (f g r : P→P→Nat)
    (h : ∀ u∈a::l, ∀ v∈a::l, Adj u v → (f u v+g u v)%2=r u v%2) :
    (edgeSum f a l+edgeSum g a l)%2=edgeSum r a l%2 := by
  induction w with
  | nil => rfl
  | @cons a b z l ha w ih =>
    have he := h a (by simp) b (by simp) ha
    have hl := ih (fun u hu v hv hadj => h u (by simp [hu]) v (by simp [hv]) hadj)
    simp only [edgeSum]
    omega

theorem crossX_eq (x : Int) (a b : P) :
    crossX x a b=ind (decide (a.1 ≤ x)≠decide (b.1 ≤ x)) := by
  unfold crossX ind
  by_cases ha : a.1 ≤ x <;> by_cases hb : b.1 ≤ x <;> simp [ha,hb] <;> omega

theorem crossRegion_eq (x y : Int) (a b : P) :
    crossRegion x y a b=ind (decide (a.1=x ∧ a.2<y)≠decide (b.1=x ∧ b.2<y)) := by
  unfold crossRegion ind
  by_cases ha : a.1=x ∧ a.2<y <;> by_cases hb : b.1=x ∧ b.2<y <;> simp [ha,hb]

theorem crossX_parity {a l z} (w : Walk a l z) (x : Int)
    (ha : a.1 ≤ x) (hz : x<z.1) :
    edgeSum (crossX x) a l%2=1 := by
  have he := edgeSum_congr w (crossX x) (fun u v => ind (decide (u.1 ≤ x)≠decide (v.1 ≤ x)))
    (fun u _ v _ _ => crossX_eq x u v)
  rw [he,walkParity (fun u => decide (u.1 ≤ x)) w]
  simp [ind,ha,show ¬z.1 ≤ x by omega]

theorem crossRegion_parity {a l z} (w : Walk a l z) (x y : Int)
    (ha : a.1≠x) (hz : z.1≠x) :
    edgeSum (crossRegion x y) a l%2=0 := by
  have he := edgeSum_congr w (crossRegion x y)
    (fun u v => ind (decide (u.1=x ∧ u.2<y)≠decide (v.1=x ∧ v.2<y)))
    (fun u _ v _ _ => crossRegion_eq x y u v)
  rw [he,walkParity (fun u => decide (u.1=x ∧ u.2<y)) w]
  simp [ind,ha,hz]

/-- Moving the vertical ray up one lattice cell changes no crossing count
when the starting vertical lattice vertex avoids both horizontal-edge ends. -/
theorem ray_up (x y : Int) (a b : P) (h : Adj a b)
    (ha : a≠(x,y)) (hb : b≠(x,y)) :
    ray x y a b=ray x (y+1) a b := by
  have hna : ¬(a.1=x ∧ a.2=y) := by
    intro hc
    exact ha (Prod.ext hc.1 hc.2)
  have hnb : ¬(b.1=x ∧ b.2=y) := by
    intro hc
    exact hb (Prod.ext hc.1 hc.2)
  unfold ray ind Adj at *
  split <;> split <;> omega

/-- Two neighboring rays differ mod2 by crossing the thin vertical strip
between them. A vertical edge at its horizontal cutoff is impossible because
it would use the forbidden vertex (x+1,y). -/
theorem ray_right (x y : Int) (a b : P) (h : Adj a b)
    (ha : a≠(x+1,y)) (hb : b≠(x+1,y)) :
    (ray x y a b+ray (x+1) y a b)%2=crossRegion (x+1) y a b%2 := by
  have hna : ¬(a.1=x+1 ∧ a.2=y) := by
    intro hc
    exact ha (Prod.ext hc.1 hc.2)
  have hnb : ¬(b.1=x+1 ∧ b.2=y) := by
    intro hc
    exact hb (Prod.ext hc.1 hc.2)
  unfold ray crossRegion ind Adj at *
  split <;> split <;> split <;> omega

theorem ray_bottom (x : Int) (a b : P) (ha : 0 ≤ a.2) :
    ray x 0 a b=0 := by
  unfold ray ind
  split <;> omega

theorem ray_top (x ymax : Int) (a b : P) (h : Adj a b)
    (ha : a.2 ≤ ymax) (hb : b.2 ≤ ymax)
    (hna : a≠(x,ymax)) (hnb : b≠(x,ymax)) :
    ray x ymax a b=crossX x a b := by
  have hna' : ¬(a.1=x ∧ a.2=ymax) := by
    intro hc
    exact hna (Prod.ext hc.1 hc.2)
  have hnb' : ¬(b.1=x ∧ b.2=ymax) := by
    intro hc
    exact hnb (Prod.ext hc.1 hc.2)
  unfold ray crossX ind Adj at *
  split <;> split <;> omega

theorem ray_step {a l z} (w : Walk a l z) (W : Int)
    (ha : a.1 = -1) (hz : z.1=W)
    (u v : P) (h : Adj u v)
    (bu : 0 ≤ u.1 ∧ u.1<W) (bv : 0 ≤ v.1 ∧ v.1<W)
    (du : ∀ p∈a::l, p≠u) (dv : ∀ p∈a::l, p≠v) :
    edgeSum (ray u.1 u.2) a l%2=edgeSum (ray v.1 v.2) a l%2 := by
  rcases u with ⟨ux,uy⟩
  rcases v with ⟨vx,vy⟩
  simp only [Adj,Prod.fst,Prod.snd] at h bu bv ⊢
  rcases h with h|h|h|h
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have hmod := edgeSum_pair_mod w (ray ux uy) (ray (ux+1) uy) (crossRegion (ux+1) uy)
      (fun p hp q hq adj => ray_right ux uy p q adj (dv p hp) (dv q hq))
    have hzero := crossRegion_parity w (ux+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst ux
    subst vy
    have hmod := edgeSum_pair_mod w (ray vx uy) (ray (vx+1) uy) (crossRegion (vx+1) uy)
      (fun p hp q hq adj => ray_right vx uy p q adj (du p hp) (du q hq))
    have hzero := crossRegion_parity w (vx+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have he := edgeSum_congr w (ray ux uy) (ray ux (uy+1))
      (fun p hp q hq adj => ray_up ux uy p q adj (du p hp) (du q hq))
    rw [he]
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst uy
    have he := edgeSum_congr w (ray ux vy) (ray ux (vy+1))
      (fun p hp q hq adj => ray_up ux vy p q adj (dv p hp) (dv q hq))
    rw [he]

theorem walk_const {a l z} (w : Walk a l z) (f : P→Nat)
    (h : ∀ u∈a::l, ∀ v∈a::l, Adj u v → f u=f v) : f a=f z := by
  induction w with
  | nil => rfl
  | @cons a b z l ha w ih =>
    have hb := h a (by simp) b (by simp) ha
    exact hb.trans (ih (fun u hu v hv hvv => h u (by simp [hu]) v (by simp [hv]) hvv))

theorem terminal_mem {a l z} (w : Walk a l z) : z∈a::l := by
  induction w with
  | nil => simp
  | @cons a b z l h w ih => exact List.mem_cons_of_mem a ih

theorem walk_append {a l b r z} (ha : Walk a l b) (hb : Walk b r z) :
    Walk a (l++r) z := by
  induction ha with
  | nil => simpa using hb
  | cons h w ih => exact Walk.cons h (ih hb)

/-- Discrete crossing theorem for a path extended one step left and right.
A vertical walk from bottom to top inside the board cannot avoid it.
Proof by parity of horizontal crossings of rays, not a topological axiom. -/
theorem extended_crossing {a l z u r v : _} (W H : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1 = -1) (hz : z.1=W)
    (hu : u.2=0) (hv : v.2=H-1)
    (bh : ∀ p∈a::l, 0 ≤ p.2 ∧ p.2<H)
    (bv : ∀ p∈u::r, 0 ≤ p.1 ∧ p.1<W)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  have hsum := walk_const vw (fun q => edgeSum (ray q.1 q.2) a l%2)
    (fun p hp q hq adj => ray_step hw W ha hz p q adj (bv p hp) (bv q hq)
      (fun c hc => disj c hc p hp) (fun c hc => disj c hc q hq))
  have hb := edgeSum_congr hw (ray u.1 u.2) (fun _ _ => 0)
    (fun p hp q _ _ => by rw [hu]; exact ray_bottom u.1 p q (bh p hp).1)
  have hm (p : P) (l : List P) : edgeSum (fun _ _ => 0) p l=0 := by
    induction l generalizing p with
    | nil => rfl
    | cons a l ih => simp [edgeSum,ih]
  have hvm := terminal_mem vw
  have htop := edgeSum_congr hw (ray v.1 v.2) (crossX v.1)
    (fun p hp q hq adj => by
      have hp' : p.2 ≤ v.2 := by have h := bh p hp; omega
      have hq' : q.2 ≤ v.2 := by have h := bh q hq; omega
      exact ray_top v.1 v.2 p q adj hp' hq'
        (by simpa using disj p hp v hvm) (by simpa using disj q hq v hvm))
  have h1 := crossX_parity hw v.1 (by have h := bv v hvm; omega)
    (by have h := bv v hvm; omega)
  rw [hb,hm,htop,h1] at hsum
  omega

theorem grid_crossing {a l z u r v : _} (W H : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1=0) (hz : z.1=W-1)
    (hu : u.2=0) (hv : v.2=H-1)
    (bh : ∀ p∈a::l, 0 ≤ p.2 ∧ p.2<H)
    (bv : ∀ p∈u::r, 0 ≤ p.1 ∧ p.1<W)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  let A : P := (-1,a.2)
  let Z : P := (W,z.2)
  have haStep : Adj A a := by left; simp [A,ha]
  have hzStep : Adj z Z := by left; simp [Z,hz]
  have hr : Walk z [Z] Z := Walk.cons hzStep (Walk.nil Z)
  have he := Walk.cons haStep (walk_append hw hr)
  apply extended_crossing W H he vw rfl rfl hu hv
  · intro p hp
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · exact bh a (by simp)
    · exact bh p (by simp)
    · exact bh p (by simp [hp])
    · exact bh z (terminal_mem hw)
  · exact bv
  · intro p hp q hq
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [A] at heq'
      omega
    · exact disj p (by simp) q hq
    · exact disj p (by simp [hp]) q hq
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [Z] at heq'
      omega

theorem ray_step_general {a l z} (w : Walk a l z) (L R : Int)
    (ha : a.1 < L) (hz : R < z.1)
    (u v : P) (h : Adj u v)
    (bu : L ≤ u.1 ∧ u.1 ≤ R) (bv : L ≤ v.1 ∧ v.1 ≤ R)
    (du : ∀ p∈a::l, p≠u) (dv : ∀ p∈a::l, p≠v) :
    edgeSum (ray u.1 u.2) a l%2=edgeSum (ray v.1 v.2) a l%2 := by
  rcases u with ⟨ux,uy⟩
  rcases v with ⟨vx,vy⟩
  simp only [Adj,Prod.fst,Prod.snd] at h bu bv ⊢
  rcases h with h|h|h|h
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have hmod := edgeSum_pair_mod w (ray ux uy) (ray (ux+1) uy) (crossRegion (ux+1) uy)
      (fun p hp q hq adj => ray_right ux uy p q adj (dv p hp) (dv q hq))
    have hzero := crossRegion_parity w (ux+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst ux
    subst vy
    have hmod := edgeSum_pair_mod w (ray vx uy) (ray (vx+1) uy) (crossRegion (vx+1) uy)
      (fun p hp q hq adj => ray_right vx uy p q adj (du p hp) (du q hq))
    have hzero := crossRegion_parity w (vx+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have he := edgeSum_congr w (ray ux uy) (ray ux (uy+1))
      (fun p hp q hq adj => ray_up ux uy p q adj (du p hp) (du q hq))
    rw [he]
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst uy
    have he := edgeSum_congr w (ray ux vy) (ray ux (vy+1))
      (fun p hp q hq adj => ray_up ux vy p q adj (dv p hp) (dv q hq))
    rw [he]

theorem extended_crossing_general {a l z u r v : _} (L R : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1 < L) (hz : R < z.1)
    (bh : ∀ p∈a::l, u.2 ≤ p.2 ∧ p.2 ≤ v.2)
    (bv : ∀ p∈u::r, L ≤ p.1 ∧ p.1 ≤ R)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  have hsum := walk_const vw (fun q => edgeSum (ray q.1 q.2) a l%2)
    (fun p hp q hq adj => ray_step_general hw L R ha hz p q adj (bv p hp) (bv q hq)
      (fun c hc => disj c hc p hp) (fun c hc => disj c hc q hq))
  have hb := edgeSum_congr hw (ray u.1 u.2) (fun _ _ => 0)
    (fun p hp q _ _ => by change ray u.1 u.2 p q = 0; unfold ray ind; have h := (bh p hp).1; split <;> omega)
  have hm (p : P) (l : List P) : edgeSum (fun _ _ => 0) p l=0 := by
    induction l generalizing p with
    | nil => rfl
    | cons a l ih => simp [edgeSum,ih]
  have hvm := terminal_mem vw
  have htop := edgeSum_congr hw (ray v.1 v.2) (crossX v.1)
    (fun p hp q hq adj => by
      have hp' : p.2 ≤ v.2 := by have h := bh p hp; omega
      have hq' : q.2 ≤ v.2 := by have h := bh q hq; omega
      exact ray_top v.1 v.2 p q adj hp' hq'
        (by simpa using disj p hp v hvm) (by simpa using disj q hq v hvm))
  have h1 := crossX_parity hw v.1 (by have h := bv v hvm; omega)
    (by have h := bv v hvm; omega)
  rw [hb,hm,htop,h1] at hsum
  omega

theorem band_crossing {a l z u r v : _} (L R : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1 ≤ L) (hz : R ≤ z.1)
    (bh : ∀ p∈a::l, u.2 ≤ p.2 ∧ p.2 ≤ v.2)
    (bv : ∀ p∈u::r, L ≤ p.1 ∧ p.1 ≤ R)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  let A : P := (a.1-1,a.2)
  let Z : P := (z.1+1,z.2)
  have haStep : Adj A a := by left; simp [A]
  have hzStep : Adj z Z := by left; simp [Z]
  have hr : Walk z [Z] Z := Walk.cons hzStep (Walk.nil Z)
  have he := Walk.cons haStep (walk_append hw hr)
  apply extended_crossing_general L R he vw (by dsimp [A]; omega) (by dsimp [Z]; omega)
  · intro p hp
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · exact bh a (by simp)
    · exact bh p (by simp)
    · exact bh p (by simp [hp])
    · exact bh z (terminal_mem hw)
  · exact bv
  · intro p hp q hq
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [A] at heq'
      omega
    · exact disj p (by simp) q hq
    · exact disj p (by simp [hp]) q hq
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [Z] at heq'
      omega

end GridCrossing

namespace RowParity
def Adj (a b : Cell) : Prop :=
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))
inductive Walk (l : List Cell) : Cell → Cell → Prop
| nil (a) : a ∈ l → Walk l a a
| cons {a b c} : a∈l → b∈l → Adj a b → Walk l b c → Walk l a c

def Connected (l : List Cell) := ∀ a∈l, ∀ b∈l, Walk l a b

theorem walk_cross (l : List Cell) (a b : Cell) (w : Walk l a b)
    (x : Nat) (ha : a.1 ≤ x) (hb : x<b.1) :
    ∃ y, (x,y)∈l ∧ (x+1,y)∈l := by
  induction w with
  | nil a hm => omega
  | @cons a b c ham hbm adj w ih =>
    by_cases hbx : b.1 ≤ x
    · exact ih hbx hb
    · have hey : a.2=b.2 := by unfold Adj at adj; omega
      have hax : a.1=x := by unfold Adj at adj; omega
      have hbb : b.1=x+1 := by unfold Adj at adj; omega
      exact ⟨a.2, by simpa [←hax] using ham, by simpa [←hbb,hey] using hbm⟩

theorem walk_end_mem {l : List Cell} {a b : Cell} (w : Walk l a b) : b∈l := by
  induction w with
  | nil a hm => exact hm
  | cons ha hb adj w ih => exact ih

theorem walk_columns (l : List Cell) (a b : Cell) (w : Walk l a b)
    (x : Nat) (ha : a.1 ≤ x) (hb : x ≤ b.1) : ∃ y, (x,y)∈l := by
  by_cases he : x=b.1
  · have hm : b ∈ l := walk_end_mem w
    exact ⟨b.2, by simpa [he] using hm⟩
  · exact (walk_cross l a b w x ha (by omega)).imp (fun _ h => h.1)

theorem column_single_length (n x : Nat) (hx : x<n)
    (tiles : List τ) (cells : τ → List Cell) (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (cross : ∀ t ∈ tiles, ∃ y, (x,y) ∈ cells t) :
    ∀ t∈tiles, ((cells t).filter (col x)).length=1 := by
  let f := fun t => (cells t).filter (col x)
  have hp := partition.filter (col x)
  rw [List.filter_flatMap,square_col n x hx] at hp
  have hlen := hp.length_eq
  simp only [List.length_map,List.length_range] at hlen
  have hpos : ∀ t ∈ tiles, 0<(f t).length := by
    intro t ht
    obtain ⟨y,hy⟩ := cross t ht
    have hm : (x,y) ∈ f t := List.mem_filter.mpr ⟨hy,by simp [col]⟩
    cases h : f t with
    | nil => simp [h] at hm
    | cons a l => simp
  have he : (tiles.flatMap f).length=tiles.length := by simpa [f,len] using hlen
  exact flatMap_single_length tiles f hpos he

theorem same_col_unique (l : List Cell) (x y z : Nat)
    (h : (l.filter (col x)).length=1) (hy : (x,y)∈l) (hz : (x,z)∈l) :
    y=z := by
  have h1 := list_length_one_of_mem (l.filter (col x)) (x,y) h
    (List.mem_filter.mpr ⟨hy, by simp [col]⟩)
  have h2 := list_length_one_of_mem (l.filter (col x)) (x,z) h
    (List.mem_filter.mpr ⟨hz, by simp [col]⟩)
  rw [h1] at h2
  simpa using h2

theorem run_from_cross (l : List Cell) (s k : Nat) (r : Nat)
    (hr : (s,r) ∈ l)
    (one : ∀ x, s ≤ x → x ≤ s+k → (l.filter (col x)).length=1)
    (edge : ∀ x, s ≤ x → x < s+k → ∃ y, (x,y)∈l ∧ (x+1,y)∈l) :
    ∀ j ≤ k, (s+j,r)∈l := by
  intro j hj
  induction j with
  | zero => simpa using hr
  | succ j ih =>
    have hj' : j ≤ k := by omega
    have hprev := ih hj'
    obtain ⟨y,hy,hyn⟩ := edge (s+j) (by omega) (by omega)
    have h := same_col_unique l (s+j) r y (one (s+j) (by omega) (by omega)) hprev hy
    rw [←h] at hyn
    simpa [Nat.add_assoc] using hyn

theorem hits_filter_length (p : α → Bool) (l : List α) :
    hits p l=(l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [hits,h,ih,Nat.add_comm]

theorem run_length (l : List Cell) (s k r : Nat)
    (run : ∀ j<k, (s+j,r)∈l) : k ≤ l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have hm := run k (by omega)
    have hend := List.length_erase_of_mem hm
    have hr : ∀ j<k, (s+j,r)∈l.erase (s+k,r) := by
      intro j hj
      have hne : (s+j,r) ≠ (s+k,r) := by
        intro h
        have hh := congrArg Prod.fst h
        simp at hh
        omega
      exact (List.mem_erase_of_ne hne).mpr (run j (by omega))
    have hb := ih (l.erase (s+k,r)) hr
    have hp : 0<l.length := by
      cases l with
      | nil => simp at hm
      | cons a tl => simp
    omega

theorem hits_run (l : List Cell) (s k r : Nat)
    (run : ∀ j<k, (s+j,r)∈l) :
    k ≤ hits (fun c => decide (c.2=r)) l := by
  rw [hits_filter_length]
  exact run_length _ s k r (fun j hj => List.mem_filter.mpr ⟨run j hj,by simp⟩)

theorem connected_common_interval (n s k : Nat) (hrange : s+k<n)
    (tiles : List τ) (cells : τ → List Cell) (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (conn : ∀ t∈tiles, Connected (cells t))
    (ext : ∀ t∈tiles, ∃ a∈cells t, ∃ b∈cells t, a.1 ≤ s ∧ s+k ≤ b.1) :
    ∀ t∈tiles, ∃ r, ∀ j ≤ k, (s+j,r)∈cells t := by
  have cross : ∀ x, s ≤ x → x ≤ s+k → ∀ t∈tiles, ∃ y, (x,y)∈cells t := by
    intro x hxs hxk t ht
    obtain ⟨a,ha,b,hb,al,br⟩ := ext t ht
    exact walk_columns _ _ _ (conn t ht a ha b hb) x (by omega) (by omega)
  intro t ht
  obtain ⟨r,hr⟩ := cross s (by omega) (by omega) t ht
  refine ⟨r,run_from_cross _ s k r hr ?_ ?_⟩
  · intro x hxs hxk
    exact column_single_length n x (by omega) tiles cells len partition (cross x hxs hxk) t ht
  · intro x hxs hxk
    obtain ⟨a,ha,b,hb,al,br⟩ := ext t ht
    exact walk_cross _ _ _ (conn t ht a ha b hb) x (by omega) (by omega)

def AxisPlacement.invRow (p : AxisPlacement) (y : Int) : Int :=
    if p.flipY then p.ty-y else y-p.ty
theorem inverseRow (p : AxisPlacement) (y : Int) :
    p.row (p.invRow y) = y := by
  unfold AxisPlacement.invRow AxisPlacement.row
  cases h : p.flipY <;> simp [h] <;> omega

theorem no_axis_large_row_tiling_auto_reference (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (larges : ∀ t ∈ tiles, n<2*hits (rowHit (ref t : Int)) ((cells t).map asInt))
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  cases ht : tiles with
  | nil =>
    simp [ht] at len
    omega
  | cons t ts =>
    have hmem : t∈tiles := by simp [ht]
    let r := (place t).invRow (ref t : Int)
    have hr : (place t).row r = (ref t : Int) := inverseRow _ _
    have hp := hits_perm (rowHit ((place t).row r)) (copies t hmem)
    conv at hp => rhs; rw [hits_map]
    have he : (fun a => rowHit ((place t).row r) ((place t).act a)) = rowHit r := by
      funext a
      exact rowHit_transport _ _ _
    rw [he,hr] at hp
    have hlarge := larges t hmem
    rw [hp] at hlarge
    exact no_axis_large_row_tiling n x odd hx proto r size hlarge
      a b ha hb adj tiles cells ref place len partition spans larges copies

theorem no_axis_connected_common_interval (n s k : Nat) (odd : n%2=1)
    (hrange : s+k<n) (long : n<2*(k+1))
    (proto : List ICell) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (conn : ∀ t∈tiles, Connected (cells t))
    (ext : ∀ t∈tiles, ∃ a∈cells t, ∃ b∈cells t, a.1 ≤ s ∧ s+k ≤ b.1)
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  classical
  have h := connected_common_interval n s k hrange tiles cells len partition conn ext
  let ref : τ→Nat := fun t => if ht : t∈tiles then Classical.choose (h t ht) else 0
  have run : ∀ t∈tiles, ∀ j ≤ k, (s+j,ref t)∈cells t := by
    intro t ht
    simpa [ref,ht] using Classical.choose_spec (h t ht)
  apply no_axis_large_row_tiling_auto_reference n s odd (by omega) proto size a b ha hb adj
      tiles cells ref place len partition
  · intro t ht
    simpa using run t ht 0 (by omega)
  · intro t ht
    have hn := hits_run (cells t) s (k+1) (ref t) (fun j hj => run t ht j (by omega))
    rw [hits_map]
    have he : (fun a => rowHit (ref t : Int) (asInt a)) = (fun c : Cell => decide (c.2=ref t)) := by
      funext c
      simp [rowHit,asInt] <;> omega
    rw [he]
    omega
  · exact copies


theorem tile_in_board (n : Nat) (tiles : List τ) (cells : τ → List Cell)
    (partition : (tiles.flatMap cells).Perm (square n))
    (t : τ) (ht : t∈tiles) (p : Cell) (hp : p∈cells t) : p.1<n ∧ p.2<n := by
  have hm : p ∈ tiles.flatMap cells := List.mem_flatMap.mpr ⟨t,ht,hp⟩
  have hs := partition.mem_iff.mp hm
  unfold square at hs
  obtain ⟨x,hx,hp'⟩ := List.mem_flatMap.mp hs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp'
  exact ⟨List.mem_range.mp hx,List.mem_range.mp hy⟩

theorem long_width_extrema (n d : Nat)
    (tiles : List τ) (cells : τ → List Cell) (place : τ→AxisPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (proto : List ICell) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1 ≤ v.1)
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    ∀ t∈tiles, ∃ a∈cells t, ∃ b∈cells t, a.1 ≤ d ∧ n-d-1 ≤ b.1 := by
  intro t ht
  have hu' : (place t).act u ∈ proto.map (place t).act := List.mem_map.mpr ⟨u,hu,rfl⟩
  have hv' : (place t).act v ∈ proto.map (place t).act := List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨a,ha,hea⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hu')
  obtain ⟨b,hb,heb⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hv')
  have hab := (tile_in_board n tiles cells partition t ht a ha).1
  have hbb := (tile_in_board n tiles cells partition t ht b hb).1
  have h1 := congrArg Prod.fst hea
  have h2 := congrArg Prod.fst heb
  cases h : (place t).flipX
  · simp [asInt,AxisPlacement.act,h] at h1 h2
    exact ⟨a,ha,b,hb,by omega,by omega⟩
  · simp [asInt,AxisPlacement.act,h] at h1 h2
    exact ⟨b,hb,a,ha,by omega,by omega⟩

/-- An odd square cannot be tiled by axis-preserving copies of a connected
n-cell prototype with longitudinal span ≥ n-d and cells in consecutive
rows, if n > 4d. Connectivity is requested for every copy. The unique
reference row and common run are derived, not assumed. -/
theorem no_axis_connected_long_width (n d : Nat) (odd : n%2=1)
    (long : 4*d<n)
    (proto : List ICell) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1 ≤ v.1)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (conn : ∀ t∈tiles, Connected (cells t))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  apply no_axis_connected_common_interval n d (n-2*d-1) odd (by omega) (by omega)
    proto size a b ha hb adj tiles cells place len partition conn
  · intro t ht
    obtain ⟨a,ha,b,hb,h1,h2⟩ :=
      long_width_extrema n d tiles cells place partition proto u v hu hv width copies t ht
    exact ⟨a,ha,b,hb,h1,by omega⟩
  · exact copies


def IAdj (a b : ICell) : Prop :=
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))
inductive IWalk (l : List ICell) : ICell → ICell → Prop
| nil (a) : a ∈ l → IWalk l a a
| cons {a b c} : a∈l → b∈l → IAdj a b → IWalk l b c → IWalk l a c
def IConnected (l : List ICell) := ∀ a∈l, ∀ b∈l, IWalk l a b

theorem iwalk_vertical (l : List ICell) (a b : ICell) (w : IWalk l a b)
    (different : a.2≠b.2) : ∃ u∈l, ∃ v∈l, v.2=u.2+1 := by
  induction w with
  | nil a hm => exact False.elim (different rfl)
  | @cons a b c ha hb adj w ih =>
    by_cases h : a.2=b.2
    · exact ih (by omega)
    · rcases adj with ⟨_,hv⟩ | ⟨he,_⟩
      · rcases hv with hv | hv
        · exact ⟨a,ha,b,hb,hv.symm⟩
        · exact ⟨b,hb,a,ha,hv.symm⟩
      · exact False.elim (h he)

def toCell (c : ICell) : Cell := (c.1.toNat,c.2.toNat)

theorem toCell_asInt (c : Cell) : toCell (asInt c)=c := by
  rcases c with ⟨x,y⟩
  simp [toCell,asInt]

theorem act_iAdj (p : AxisPlacement) (a b : ICell) (adj : IAdj a b) :
    IAdj (p.act a) (p.act b) := by
  unfold IAdj at adj ⊢
  unfold AxisPlacement.act AxisPlacement.row
  cases hx : p.flipX <;> cases hy : p.flipY <;> simp [hx,hy] <;> omega

theorem asInt_adj (a b : Cell) (h : IAdj (asInt a) (asInt b)) : Adj a b := by
  unfold IAdj asInt at h
  unfold Adj
  simp at h
  omega

theorem actual_cell_mem (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act)) (u : ICell) (hu : u∈proto) :
    toCell (p.act u)∈cells := by
  have hm : p.act u ∈ proto.map p.act := List.mem_map.mpr ⟨u,hu,rfl⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr hm)
  rw [←he,toCell_asInt]
  exact ha

theorem actual_cell_int (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act)) (u : ICell) (hu : u∈proto) :
    asInt (toCell (p.act u))=p.act u := by
  have hm : p.act u ∈ proto.map p.act := List.mem_map.mpr ⟨u,hu,rfl⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr hm)
  rw [←he,toCell_asInt]

theorem iwalk_transport (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act)) (u v : ICell)
    (w : IWalk proto u v) :
    Walk cells (toCell (p.act u)) (toCell (p.act v)) := by
  induction w with
  | nil a ha => exact Walk.nil _ (actual_cell_mem proto cells p copies a ha)
  | @cons a b c ha hb adj w ih =>
    apply Walk.cons (actual_cell_mem proto cells p copies a ha)
        (actual_cell_mem proto cells p copies b hb) _ ih
    apply asInt_adj
    rw [actual_cell_int proto cells p copies a ha,actual_cell_int proto cells p copies b hb]
    exact act_iAdj p a b adj

theorem connected_transport (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act))
    (conn : IConnected proto) : Connected cells := by
  intro a ha b hb
  have ha' : asInt a ∈ cells.map asInt := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hb' : asInt b ∈ cells.map asInt := List.mem_map.mpr ⟨b,hb,rfl⟩
  obtain ⟨u,hu,he⟩ := List.mem_map.mp (copies.mem_iff.mp ha')
  obtain ⟨v,hv,hf⟩ := List.mem_map.mp (copies.mem_iff.mp hb')
  have w := iwalk_transport proto cells p copies u v (conn u hu v hv)
  rw [he,hf,toCell_asInt,toCell_asInt] at w
  exact w

/-- All-axis-preserving portion of the long-width tiling exclusion.
Only the prototype is assumed connected, nonflat, large in x.
Connectedness of copies and vertical edge are both derived. -/
theorem no_axis_long_width (n d : Nat) (odd : n%2=1)
    (long : 4*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1 ≤ v.1)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  obtain ⟨a',ha',b',hb',adj⟩ := iwalk_vertical proto a b (conn a ha b hb) nonflat
  exact no_axis_connected_long_width n d odd long proto size a' b' ha' hb' adj
    u v hu hv width tiles cells place len partition
    (fun t ht => connected_transport proto (cells t) (place t) (copies t ht) conn) copies

end RowParity

namespace RowParity

structure FullPlacement where
  swap : Bool
  axis : AxisPlacement

def FullPlacement.act (p : FullPlacement) (c : ICell) : ICell :=
  p.axis.act (if p.swap then (c.2,c.1) else c)

def FullPlacement.offset (p : FullPlacement) (n d : Nat) : Nat :=
  (if p.axis.flipX then p.axis.tx-(n-d-1:Nat) else p.axis.tx).toNat

theorem iwalk_columns (l : List ICell) (a b : ICell) (w : IWalk l a b)
    (x : Int) (ha : a.1 ≤ x) (hb : x ≤ b.1) : ∃ y, (x,y)∈l := by
  induction w with
  | nil a hm =>
    have he : a.1=x := by omega
    exact ⟨a.2,by simpa [←he] using hm⟩
  | @cons a b c ham hbm adj w ih =>
    by_cases hbx : b.1 ≤ x
    · exact ih hbx hb
    · rcases adj with ⟨he,_⟩ | ⟨hey,hx⟩
      · omega
      · have hax : a.1=x := by omega
        exact ⟨a.2,by simpa [←hax] using ham⟩

theorem profile_span (proto : List ICell) (conn : IConnected proto) (n d : Nat)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat)) :
    ∀ x<n-d, 0<AxisForce.hits (AxisForce.eqAt x) (proto.map (fun c=>c.1.toNat)) := by
  intro x hx
  obtain ⟨y,hy⟩ := iwalk_columns proto u v (conn u hu v hv) (x:Int) (by omega) (by omega)
  have hm : x∈proto.map (fun c=>c.1.toNat) := List.mem_map.mpr ⟨(x,y),hy,by simp⟩
  have hpos : ∀ (l : List Nat), x∈l → 0<AxisForce.hits (AxisForce.eqAt x) l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl|hm
      · simp [AxisForce.hits,AxisForce.eqAt] <;> omega
      · have hp := ih hm
        simp only [AxisForce.hits]
        omega
  exact hpos _ hm

theorem horizontal_profile (proto : List ICell) (n d : Nat)
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-d:Nat))
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (cells : List Cell) (p : FullPlacement) (horizontal : p.swap=false)
    (copies : (cells.map asInt).Perm (proto.map p.act)) :
    (cells.map Prod.fst).Perm
      ((proto.map (fun c=>c.1.toNat)).map (AxisForce.shiftX (n-d) (p.offset n d) p.axis.flipX)) := by
  have hoff : 0 ≤  (if p.axis.flipX then p.axis.tx-(n-d-1:Nat) else p.axis.tx) := by
    cases hf : p.axis.flipX
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩))
      have he' := congrArg Prod.fst he
      simp [asInt,FullPlacement.act,AxisPlacement.act,horizontal,hf,left] at he'
      simp [hf]
      omega
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))
      have he' := congrArg Prod.fst he
      simp [asInt,FullPlacement.act,AxisPlacement.act,horizontal,hf,right] at he'
      simp [hf]
      omega
  have hp := copies.map (fun c=>c.1.toNat)
  simp [List.map_map,Function.comp_def,asInt] at hp
  rw [List.map_map]
  have he : proto.map (fun c => (p.act c).1.toNat) =
      proto.map (fun c => AxisForce.shiftX (n-d) (p.offset n d) p.axis.flipX c.1.toNat) := by
    apply List.map_congr_left
    intro c hc
    have hb := bound c hc
    unfold FullPlacement.offset FullPlacement.act AxisPlacement.act AxisForce.shiftX
    cases hf : p.axis.flipX <;> simp [hf,horizontal] at *
    · omega
    · omega
  change (cells.map Prod.fst).Perm (proto.map (fun c => AxisForce.shiftX (n-d) (p.offset n d) p.axis.flipX c.1.toNat))
  rw [←he]
  exact hp

theorem vertical_width (proto : List ICell) (d : Nat)
    (spread : ∀ a∈proto, ∀ b∈proto, a.2 ≤ b.2+(d:Int))
    (cells : List Cell) (p : FullPlacement) (vertical : p.swap=true)
    (copies : (cells.map asInt).Perm (proto.map p.act)) :
    ∀ c∈cells, ∀ e∈cells, c.1 ≤ e.1+d := by
  intro c hc e he
  obtain ⟨a,ha,h1⟩ := List.mem_map.mp
    (copies.mem_iff.mp (List.mem_map.mpr ⟨c,hc,rfl⟩))
  obtain ⟨b,hb,h2⟩ := List.mem_map.mp
    (copies.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩))
  have h1' := congrArg Prod.fst h1
  have h2' := congrArg Prod.fst h2
  have h3 := spread a ha b hb
  have h4 := spread b hb a ha
  cases hf : p.axis.flipX <;>
    simp [FullPlacement.act,AxisPlacement.act,asInt,vertical,hf] at h1' h2' <;> omega

theorem no_mixed_long_width_near_edge (n d : Nat) (odd : n%2=1)
    (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-d:Nat))
    (spread : ∀ a∈proto, ∀ b∈proto, a.2 ≤ b.2+(d:Int))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act))
    (near : ∀ t∈tiles, (place t).swap=true →
       ∃ e∈cells t, e.1 < d ∨ n-d ≤ e.1) : False := by
  let orient := fun t => !(place t).swap
  have hspan := profile_span proto conn n d u v hu hv left right
  have hall := AxisForce.force_horizontal_near_edge n d long
    (proto.map (fun c=>c.1.toNat)) (by simp [size])
    (by intro y hy; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy; have hb := bound c hc; omega)
    hspan tiles cells orient (fun t=>(place t).offset n d) (fun t=>(place t).axis.flipX)
    len (by exact partition)
    (by
      intro t ht ho
      exact horizontal_profile proto n d bound u v hu hv left right (cells t) (place t) (by simpa [orient] using ho) (copies t ht))
    (by
      intro t ht ho
      exact vertical_width proto d spread (cells t) (place t) (by simpa [orient] using ho) (copies t ht))
    (by intro t ht ho; exact near t ht (by simpa [orient] using ho))
  apply no_axis_long_width n d odd (by omega) proto size conn a b ha hb nonflat u v hu hv
    (by omega) tiles cells (fun t => (place t).axis) len partition
  intro t ht
  have he : (place t).swap=false := by simpa [orient] using hall t ht
  have heq : (place t).act=(place t).axis.act := by
    funext c
    simp [FullPlacement.act,he]
  simpa [heq] using copies t ht


def swapCell (c : Cell) : Cell := (c.2,c.1)
def swapI (c : ICell) : ICell := (c.2,c.1)

theorem rectangle_count (xs ys : List Nat) (a b : Nat) :
    (xs.flatMap fun x => ys.map fun y => (x,y)).countP
      (fun c => decide (c.1=a) && decide (c.2=b)) =
      xs.countP (fun x => decide (x=a)) * ys.countP (fun y => decide (y=b)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons]
    by_cases he : x=a <;> simp [he,Nat.add_mul,Nat.mul_comm,Nat.add_comm,Function.comp_def]

theorem square_swap_perm (n : Nat) : ((square n).map swapCell).Perm (square n) := by
  classical
  apply List.perm_iff_count.mpr
  intro c
  simp only [List.count_eq_countP, Bool.beq_eq_decide_eq]
  change (((square n).map swapCell).countP (fun x => decide (x=c))) =
    ((square n).countP (fun x => decide (x=c)))
  rw [List.countP_map]
  simp only [Function.comp_def]
  have he : (fun x : Cell => decide (swapCell x = c)) =
      (fun x => decide (x.1=c.2) && decide (x.2=c.1)) := by
    funext x
    rcases x with ⟨x,y⟩
    rcases c with ⟨a,b⟩
    simp [swapCell,Bool.and_comm]
  have he' : (fun x : Cell => decide (x=c)) =
      (fun x => decide (x.1=c.1) && decide (x.2=c.2)) := by
    funext x
    rcases x with ⟨x,y⟩
    rcases c with ⟨a,b⟩
    simp
  rw [he,he']
  unfold square
  rw [rectangle_count,rectangle_count,Nat.mul_comm]

def FullPlacement.rotate (p : FullPlacement) : FullPlacement :=
    ⟨!p.swap,⟨p.axis.flipY,p.axis.flipX,p.axis.ty,p.axis.tx⟩⟩

theorem rotate_act (p : FullPlacement) (c : ICell) :
    p.rotate.act c = swapI (p.act c) := by
  unfold FullPlacement.rotate FullPlacement.act swapI AxisPlacement.act AxisPlacement.row
  cases h : p.swap <;> simp [h]

theorem no_mixed_long_width_either_edge (n d : Nat) (odd : n%2=1)
    (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-d:Nat))
    (spread : ∀ a∈proto, ∀ b∈proto, a.2 ≤ b.2+(d:Int))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act))
    (near : (∀ t∈tiles, (place t).swap=true →
       ∃ e∈cells t, e.1 < d ∨ n-d ≤ e.1) ∨
      (∀ t∈tiles, (place t).swap=false →
       ∃ e∈cells t, e.2 < d ∨ n-d ≤ e.2)) : False := by
  rcases near with hn|hn
  · exact no_mixed_long_width_near_edge n d odd long proto size conn a b ha hb nonflat
      u v hu hv left right bound spread tiles cells place len partition copies hn
  · let cells' := fun t => (cells t).map swapCell
    let place' := fun t => (place t).rotate
    have hp := (partition.map swapCell).trans (square_swap_perm n)
    have hp' : (tiles.flatMap cells').Perm (square n) := by
      simpa [List.map_flatMap,cells'] using hp
    have hc' : ∀ t∈tiles, ((cells' t).map asInt).Perm (proto.map (place' t).act) := by
      intro t ht
      have hc := (copies t ht).map swapI
      simp only [List.map_map] at hc ⊢
      have he : swapI ∘ asInt = asInt ∘ swapCell := by
        funext c
        rfl
      have hf : swapI ∘ (place t).act = (place' t).act := by
        funext c
        exact (rotate_act (place t) c).symm
      rw [he,hf] at hc
      simpa [cells',List.map_map] using hc
    have hn' : ∀ t∈tiles, (place' t).swap=true → ∃ e∈cells' t,e.1 < d ∨ n-d ≤ e.1 := by
      intro t ht hs
      have hs' : (place t).swap=false := by simpa [place',FullPlacement.rotate] using hs
      obtain ⟨e,he,hside⟩ := hn t ht hs'
      exact ⟨swapCell e,List.mem_map.mpr ⟨e,he,rfl⟩,hside⟩
    exact no_mixed_long_width_near_edge n d odd long proto size conn a b ha hb nonflat
      u v hu hv left right bound spread tiles cells' place' len hp' hc' hn'

end RowParity

namespace RowParity

theorem iwalk_vertical_cross (l : List ICell) (a b : ICell) (w : IWalk l a b)
    (j : Int) (lo : a.2 ≤ j) (hi : j<b.2) :
    ∃ u∈l, ∃ v∈l, u.2=j ∧ v.2=j+1 ∧ u.1=v.1 := by
  induction w with
  | nil a hm => omega
  | @cons a b c ha hb adj w ih =>
    by_cases h : b.2 ≤ j
    · exact ih h hi
    · unfold IAdj at adj
      rcases adj with ⟨hx,hy⟩|⟨hy,hx⟩
      · exact ⟨a,ha,b,hb,by omega,by omega,hx⟩
      · omega

theorem column_max (l : List ICell) (x : Int)
    (h : ∃ c∈l, c.1=x) : ∃ c∈l, c.1=x ∧ ∀ e∈l, e.1=x → e.2 ≤ c.2 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    classical
    by_cases ht : ∃ c∈l, c.1=x
    · obtain ⟨c,hc,hcx,hmax⟩ := ih ht
      by_cases ha : a.1=x ∧ c.2<a.2
      · refine ⟨a,by simp,ha.1,?_⟩
        intro e he hx
        rcases List.mem_cons.mp he with rfl|he
        · omega
        · have hk := hmax e he hx
          omega
      · refine ⟨c,by simp [hc],hcx,?_⟩
        intro e he hx
        rcases List.mem_cons.mp he with rfl|he
        · omega
        · exact hmax e he hx
    · have ha : a.1=x := by
        obtain ⟨c,hc,hcx⟩ := h
        rcases List.mem_cons.mp hc with rfl|hc
        · exact hcx
        · exact False.elim (ht ⟨c,hc,hcx⟩)
      refine ⟨a,by simp,ha,?_⟩
      intro e he hx
      rcases List.mem_cons.mp he with rfl|he
      · omega
      · exact False.elim (ht ⟨e,he,hx⟩)

def hasAbove (s : List ICell) (c : ICell) : Bool := decide ((c.1,c.2+1)∈s)

theorem complementary_filter_lengths (l : List α) (p : α→Bool) :
    (l.filter p).length+(l.filter (fun a=> !(p a))).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,List.filter_cons]
    cases h : p a <;> simp [h] <;> omega

/-- The height/width budget for a connected n-cell tile. If all columns
0..width−1 occur, vertical spread between any two members is at most
n−width. No spanning tree theorem is assumed: choose one top cell in
each column, and a distinct lower cell of a vertical edge for each
crossed row gap. These two witnesses lie in complementary lists. -/
theorem connected_spread_budget (s : List ICell) (n w : Nat)
    (size : s.length=n) (conn : IConnected s)
    (columns : ∀ x<w, ∃ c∈s, c.1=(x:Int))
    (a b : ICell) (ha : a∈s) (hb : b∈s) :
    a.2  ≤  b.2+(n-w:Int) := by
  let tops := s.filter (fun a => !(hasAbove s a))
  let others := s.filter (hasAbove s)
  have htop : w ≤ tops.length := by
    let tx := tops.map fun c => c.1.toNat
    have hcov : ∀ x∈List.range w, x∈tx := by
      intro x hx
      obtain ⟨c,hc,hcx,hmax⟩ := column_max s (x:Int) (columns x (List.mem_range.mp hx))
      have hn : (c.1,c.2+1)∉s := by
        intro h
        have he := hmax (c.1,c.2+1) h hcx
        simp only at he
        omega
      have hm : c∈tops := List.mem_filter.mpr ⟨hc,by simp [hasAbove,hn]⟩
      apply List.mem_map.mpr
      exact ⟨c,hm,by omega⟩
    have hl := AxisForce.cover_length (List.range w) tx List.nodup_range hcov
    simpa [tx] using hl
  have hsum := complementary_filter_lengths s (hasAbove s)
  change others.length+tops.length=s.length at hsum
  rw [size] at hsum
  by_cases hab : a.2 ≤ b.2
  · omega
  · let D := (a.2-b.2).toNat
    let oy := others.map fun c => (c.2-b.2).toNat
    have hcov : ∀ j∈List.range D, j∈oy := by
      intro j hj
      have hj' := List.mem_range.mp hj
      have hlo : b.2 ≤ b.2+(j:Int) := by omega
      have hhi : b.2+(j:Int)<a.2 := by dsimp [D] at hj'; omega
      obtain ⟨u,hu,v,hv,huy,hvy,hx⟩ :=
        iwalk_vertical_cross s b a (conn b hb a ha) (b.2+(j:Int)) hlo hhi
      have hva : (u.1,u.2+1)=v := by apply Prod.ext <;> omega
      have hm : u∈others := List.mem_filter.mpr ⟨hu,by simp [hasAbove,hva,hv]⟩
      exact List.mem_map.mpr ⟨u,hm,by omega⟩
    have hlen := AxisForce.cover_length (List.range D) oy List.nodup_range hcov
    have hother : D ≤ others.length := by simpa [oy] using hlen
    dsimp [D] at hother
    omega

theorem flat_profile_nodup (s : List ICell) (nd : s.Nodup)
    (nonneg : ∀ a∈s, 0 ≤ a.1)
    (flat : ∀ a∈s, ∀ b∈s, a.2=b.2) :
    (s.map fun c => c.1.toNat).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    have hd := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have na := nonneg a (by simp)
      have nb := nonneg b (by simp [hb])
      have hy := flat a (by simp) b (by simp [hb])
      have hx : a.1=b.1 := by simp only at he; omega
      have hEq : a=b := Prod.ext hx hy
      exact hd.1 (hEq ▸ hb)
    · exact ih hd.2 (fun b hb => nonneg b (by simp [hb]))
        (fun b hb c hc => flat b (by simp [hb]) c (by simp [hc]))

theorem nonflat_of_width (s : List ICell) (n w : Nat) (nd : s.Nodup)
    (len : s.length=n) (short : w<n)
    (bounds : ∀ c∈s, 0 ≤ c.1 ∧ c.1<(w:Int)) :
    ∃ a∈s, ∃ b∈s, a.2≠b.2 := by
  classical
  by_cases h : ∃ a∈s, ∃ b∈s, a.2≠b.2
  · exact h
  · have hf : ∀ a∈s, ∀ b∈s, a.2=b.2 := by
      intro a ha b hb
      by_cases hEq : a.2=b.2
      · exact hEq
      · exact False.elim (h ⟨a,ha,b,hb,hEq⟩)
    have nd' := flat_profile_nodup s nd (fun a ha => (bounds a ha).1) hf
    have hc : ∀ x∈s.map (fun a=>a.1.toNat), x∈List.range w := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have hb := bounds a ha
      apply List.mem_range.mpr
      omega
    have hh := AxisForce.cover_length _ _ nd' hc
    simp [len] at hh
    omega

end RowParity

namespace RowParity

theorem swapI_adj (a b : ICell) (h : IAdj a b) : IAdj (swapI a) (swapI b) := by
  unfold IAdj swapI at *
  simp at *
  omega

theorem swapI_walk (l : List ICell) (a b : ICell) (w : IWalk l a b) :
    IWalk (l.map swapI) (swapI a) (swapI b) := by
  induction w with
  | nil a ha => exact IWalk.nil _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  | @cons a b c ha hb adj w ih =>
    exact IWalk.cons (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,rfl⟩) (swapI_adj a b adj) ih

theorem swapI_connected (proto : List ICell) (conn : IConnected proto) :
    IConnected (proto.map swapI) := by
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact swapI_walk proto u v (conn u hu v hv)

theorem full_connected (proto : List ICell) (l : List Cell) (p : FullPlacement)
    (conn : IConnected proto) (copies : (l.map asInt).Perm (proto.map p.act)) :
    Connected l := by
  cases hs : p.swap
  · apply connected_transport proto l p.axis _ conn
    have he : p.act=p.axis.act := by funext c; simp [FullPlacement.act,hs]
    simpa [he] using copies
  · apply connected_transport (proto.map swapI) l p.axis _ (swapI_connected proto conn)
    have he : p.act=p.axis.act ∘ swapI := by funext c; simp [FullPlacement.act,hs,swapI]
    simpa [List.map_map,he] using copies

theorem walk_as_grid (l : List Cell) {a b : Cell} (w : Walk l a b) :
    ∃ path, GridCrossing.Walk (asInt a) path (asInt b) ∧
      ∀ c∈asInt a::path, c∈l.map asInt := by
  induction w with
  | nil a ha =>
    refine ⟨[],GridCrossing.Walk.nil _,?_⟩
    intro c hc
    simp at hc
    subst c
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  | @cons a b c ha hb adj w ih =>
    obtain ⟨path,hp,hm⟩ := ih
    have had : GridCrossing.Adj (asInt a) (asInt b) := by
      unfold GridCrossing.Adj asInt Adj at *
      simp at *
      omega
    refine ⟨asInt b::path,GridCrossing.Walk.cons had hp,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · subst x
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
    · exact hm x he

theorem full_extrema (n d : Nat)
    (proto : List ICell) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1 ≤ v.1)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act))
    (t : τ) (ht : t∈tiles) :
    ∃ a∈cells t, ∃ b∈cells t,
      (if (place t).swap then a.2 ≤ d ∧ n-d-1 ≤ b.2 else a.1 ≤ d ∧ n-d-1 ≤ b.1) := by
  have hu' : (place t).act u ∈ proto.map (place t).act := List.mem_map.mpr ⟨u,hu,rfl⟩
  have hv' : (place t).act v ∈ proto.map (place t).act := List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨a,ha,hea⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hu')
  obtain ⟨b,hb,heb⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hv')
  have hab := tile_in_board n tiles cells partition t ht a ha
  have hbb := tile_in_board n tiles cells partition t ht b hb
  cases hs : (place t).swap
  · have h1 := congrArg Prod.fst hea
    have h2 := congrArg Prod.fst heb
    cases hf : (place t).axis.flipX
    · simp [asInt,FullPlacement.act,AxisPlacement.act,hs,hf] at h1 h2
      exact ⟨a,ha,b,hb,by simp [hs]; omega⟩
    · simp [asInt,FullPlacement.act,AxisPlacement.act,hs,hf] at h1 h2
      exact ⟨b,hb,a,ha,by simp [hs]; omega⟩
  · have h1 := congrArg Prod.snd hea
    have h2 := congrArg Prod.snd heb
    cases hf : (place t).axis.flipY
    · simp [asInt,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,hs,hf] at h1 h2
      exact ⟨a,ha,b,hb,by simp [hs]; omega⟩
    · simp [asInt,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,hs,hf] at h1 h2
      exact ⟨b,hb,a,ha,by simp [hs]; omega⟩

theorem square_hits_cell_le_one (n : Nat) (c : Cell) :
    hits (fun p => decide (p=c)) (square n) ≤ 1 := by
  have h : (fun p : Cell => decide (p=c)) =
     (fun p => decide (p.1=c.1) && decide (p.2=c.2)) := by
    funext p
    rcases p with ⟨x,y⟩
    rcases c with ⟨a,b⟩
    simp
  have he : ∀ (p : Cell→Bool) (l : List Cell), hits p l = l.countP p := by
    intro p l
    induction l with
    | nil => rfl
    | cons a l ih => simp [hits,List.countP_cons,ih,Nat.add_comm]
  rw [h,he]
  unfold square
  rw [rectangle_count,List.countP_eq_length_filter,List.countP_eq_length_filter,
      filter_range_eq,filter_range_eq]
  split <;> split <;> simp

theorem disjoint_tile_cells (n : Nat) (tiles : List τ) (cells : τ→List Cell)
    (partition : (tiles.flatMap cells).Perm (square n))
    (t u : τ) (ht : t∈tiles) (hu : u∈tiles) (hne : t≠u)
    (c : Cell) (hc : c∈cells t) (hd : c∈cells u) : False := by
  have hcount : 2 ≤ hits (fun p=>decide (p=c)) (tiles.flatMap cells) := by
    clear partition
    induction tiles with
    | nil => simp at ht
    | cons a l ih =>
      rw [List.flatMap_cons,hits_append]
      by_cases hta : t=a
      · subst a
        have hu' : u∈l := (List.mem_cons.mp hu).resolve_left hne.symm
        have h1 := hits_pos_mem (fun p=>decide (p=c)) (cells t) c hc (by simp)
        have h2 := hits_pos_mem (fun p=>decide (p=c)) (l.flatMap cells) c
          (List.mem_flatMap.mpr ⟨u,hu',hd⟩) (by simp)
        omega
      · have ht' : t∈l := (List.mem_cons.mp ht).resolve_left hta
        by_cases hua : u=a
        · subst a
          have h1 := hits_pos_mem (fun p=>decide (p=c)) (cells u) c hd (by simp)
          have h2 := hits_pos_mem (fun p=>decide (p=c)) (l.flatMap cells) c
            (List.mem_flatMap.mpr ⟨t,ht',hc⟩) (by simp)
          omega
        · have hu' : u∈l := (List.mem_cons.mp hu).resolve_left hua
          have h := ih ht' hu'
          omega
  rw [hits_perm _ partition] at hcount
  have hh := square_hits_cell_le_one n c
  omega

theorem either_edge_from_crossing (n d : Nat) (long : 4*d<n)
    (proto : List ICell) (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1 ≤ v.1)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    (∀ t∈tiles, (place t).swap=true → ∃ e∈cells t, e.1 < d ∨ n-d ≤ e.1) ∨
    (∀ t∈tiles, (place t).swap=false → ∃ e∈cells t, e.2 < d ∨ n-d ≤ e.2) := by
  classical
  by_cases hv : ∀ t∈tiles, (place t).swap=true → ∃ e∈cells t, e.1 < d ∨ n-d ≤ e.1
  · exact Or.inl hv
  by_cases hh : ∀ t∈tiles, (place t).swap=false → ∃ e∈cells t, e.2 < d ∨ n-d ≤ e.2
  · exact Or.inr hh
  exfalso
  simp only [Classical.not_forall,_root_.not_imp,not_exists,not_or] at hv hh
  obtain ⟨tv,hvt,hswap,vc⟩ := hv
  obtain ⟨th,hht,hunswap,hc⟩ := hh
  obtain ⟨a,ha,b,hb,he⟩ := full_extrema n d proto u v hu hv width tiles cells place partition copies th hht
  obtain ⟨c,hc',z,hz,ve⟩ := full_extrema n d proto u v hu hv width tiles cells place partition copies tv hvt
  simp [hunswap] at he
  simp [hswap] at ve
  obtain ⟨l,hw,hl⟩ := walk_as_grid _ (full_connected proto (cells th) (place th) conn (copies th hht) a ha b hb)
  obtain ⟨r,vw,hr⟩ := walk_as_grid _ (full_connected proto (cells tv) (place tv) conn (copies tv hvt) c hc' z hz)
  apply GridCrossing.band_crossing (d:Int) (n-d-1:Nat) hw vw
  · simp [asInt]; omega
  · simp [asInt]; omega
  · intro p hp
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hl p hp)
    have hh : ¬(e.2 < d ∨ n-d ≤ e.2) := fun h => hc e ⟨hem,h⟩
    simp [asInt]
    omega
  · intro p hp
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hr p hp)
    have hh : ¬(e.1 < d ∨ n-d ≤ e.1) := fun h => vc e ⟨hem,h⟩
    simp [asInt]
    omega
  · intro p hp q hq heq
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hl p hp)
    obtain ⟨f,hfm,heq'⟩ := List.mem_map.mp (hr q hq)
    have he : f=e := by
      have h := congrArg toCell (heq'.trans heq.symm)
      simpa [toCell_asInt] using h
    subst f
    exact disjoint_tile_cells n tiles cells partition th tv hht hvt
      (by intro h; subst tv; simp [hunswap] at hswap) e hem hfm

theorem no_d4_long_width (n d : Nat) (odd : n%2=1)
    (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-d:Nat))
    (spread : ∀ a∈proto, ∀ b∈proto, a.2 ≤ b.2+(d:Int))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False :=
  no_mixed_long_width_either_edge n d odd long proto size conn a b ha hb nonflat
    u v hu hv left right bound spread tiles cells place len partition copies
    (either_edge_from_crossing n d (by omega) proto conn u v hu hv (by omega) tiles cells place partition copies)


/-- Fully geometric long-width exclusion. The short-axis budget and
orientation confinement both derived from prototype connectedness and exact
board coverage. Coordinates of source normalized longitudinally. -/
theorem no_d4_long_width_full (n d : Nat) (odd : n%2=1)
    (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-d:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  apply no_d4_long_width n d odd long proto size conn a b ha hb nonflat u v hu hv left right bound ?_ tiles cells place len partition copies
  · intro x hx y hy
    have hc : ∀ j<n-d, ∃ c∈proto, c.1=(j:Int) := by
      intro j hj
      obtain ⟨r,hr⟩ := iwalk_columns proto u v (conn u hu v hv) (j:Int) (by omega) (by omega)
      exact ⟨(j,r),hr,rfl⟩
    have h := connected_spread_budget proto n (n-d) size conn hc x y hx hy
    omega


/-- A connected n-cell polyomino of exact width n−d cannot tile
the odd square when d>0 and n>2d²+6d. No nonflatness hypothesis:
it follows from n distinct cells and width < n. -/
theorem no_d4_long_polyomino (n d : Nat) (odd : n%2=1)
    (positive : 0<d) (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-d:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨a,ha,b,hb,nonflat⟩ := nonflat_of_width proto n (n-d) distinct size (by omega) bound
  exact no_d4_long_width_full n d odd long proto size conn a b ha hb nonflat
    u v hu hv left right bound tiles cells place len partition copies

theorem no_d4_width_minus_two_large (n : Nat) (odd : n%2=1)
    (large : 20<n)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1<(n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False :=
  no_d4_long_polyomino n 2 odd (by decide) (by omega) proto size distinct conn
    u v hu hv left (by simpa [Nat.sub_sub] using right) bound tiles cells place len partition copies

end RowParity


-- Verified shared module: FiniteNormalize
namespace RowParity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def translateDown (k : Int) (c : ICell) : ICell := (c.1,c.2-k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem translateDown_inj (k : Int) : ∀ ⦃a b : ICell⦄, translateDown k a = translateDown k b → a=b := by
  intro a b h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    exact he
  · have he := congrArg Prod.snd h
    simp [translateDown] at he
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem minimum_y (s : List ICell) (nonempty : s ≠ []) :
    ∃ c∈s, ∀ a∈s, c.2 ≤ a.2 := by
  induction s with
  | nil => contradiction
  | cons c s ih =>
    by_cases h : s=[]
    · subst s; exact ⟨c,by simp,by simp⟩
    · obtain ⟨a,ha,hmin⟩ := ih h
      by_cases hca : c.2 ≤ a.2
      · refine ⟨c,by simp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · omega
        · have hb' := hmin b hb
          omega
      · refine ⟨a,by simp [ha],?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · omega
        · exact hmin b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem translateDown_adj (k : Int) {a b : ICell} (h : IAdj a b) :
    IAdj (translateDown k a) (translateDown k b) := by
  simp only [IAdj,translateDown] at *
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem translateDown_walk (k : Int) {s : List ICell} {a b : ICell}
    (w : IWalk s a b) :
    IWalk (s.map (translateDown k)) (translateDown k a) (translateDown k b) := by
  induction w with
  | nil a ha => exact IWalk.nil _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  | @cons a b c ha hb adj w ih =>
    exact IWalk.cons (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,rfl⟩)
      (translateDown_adj k adj) ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem translateDown_conn (k : Int) {s : List ICell} (h : IConnected s) :
    IConnected (s.map (translateDown k)) := by
  intro a ha b hb
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  exact translateDown_walk k (h a' ha' b' hb')

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def FullPlacement.shiftSourceY (p : FullPlacement) (k : Int) : FullPlacement :=
  { p with axis := { p.axis with
      tx := p.axis.tx + (if p.swap then (if p.axis.flipX then -k else k) else 0)
      ty := p.axis.ty + (if p.swap then 0 else (if p.axis.flipY then -k else k)) } }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shifted_act (p : FullPlacement) (k : Int) (c : ICell) :
    (p.shiftSourceY k).act (translateDown k c) = p.act c := by
  cases p with
  | mk swap axis =>
    cases axis with
    | mk fx fy tx ty =>
      cases swap <;> cases fx <;> cases fy <;>
        simp [FullPlacement.shiftSourceY,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,
          translateDown] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shift_copies (s : List ICell) (k : Int) (p : FullPlacement) :
    (s.map (translateDown k)).map (p.shiftSourceY k).act = s.map p.act := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact shifted_act p k c

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalize_width_two (n : Nat) (hn : 3 ≤ n)
    (s : List ICell) (size : s.length=n) (nd : s.Nodup) (conn : IConnected s)
    (u v : ICell) (hu : u∈s) (hv : v∈s)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈s, 0 ≤ c.1 ∧ c.1 < (n-2:Nat)) :
    ∃ k : Int,
      let z := s.map (translateDown k)
      z.Nodup ∧ z.length=n ∧ IConnected z ∧
      (∀ c∈z, 0 ≤ c.1 ∧ c.1 < (n-2:Nat) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2) ∧
      (∀ j < n-2, ∃ c∈z, c.1=(j:Int)) ∧
      (∃ c∈z, c.2=0) := by
  have cols : ∀ j < n-2, ∃ c∈s, c.1=(j:Int) := by
    intro j hj
    obtain ⟨r,hr⟩ := iwalk_columns s u v (conn u hu v hv) (j:Int) (by omega) (by omega)
    exact ⟨(j,r),hr,rfl⟩
  obtain ⟨m,hm,hmin⟩ := minimum_y s (by intro h; simp [h] at hu)
  refine ⟨m.2, ?_, by simpa using size, translateDown_conn _ conn, ?_, ?_, ?_⟩
  · exact List.Pairwise.map (translateDown _) (fun _ _ h he => h (translateDown_inj _ he)) nd
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have h := bound a ha
    have lo := hmin a ha
    have hi := connected_spread_budget s n (n-2) size conn cols a m ha hm
    simp only [translateDown]
    omega
  · intro j hj
    obtain ⟨a,ha,h⟩ := cols j hj
    exact ⟨translateDown m.2 a,List.mem_map.mpr ⟨a,ha,rfl⟩,h⟩
  · exact ⟨translateDown m.2 m,List.mem_map.mpr ⟨m,hm,rfl⟩,by simp [translateDown]⟩
end RowParity


-- Verified shared module: FiniteShapes
namespace RowParity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem count_one_of_nodup {α : Type} [DecidableEq α] (s : List α) (nd : s.Nodup)
    (a : α) (ha : a∈s) : s.count a=1 := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [List.count_cons, List.count_eq_zero_of_not_mem hnd.1]
    · have hne : b≠a := by intro h; rw [h] at hnd; exact hnd.1 ha
      simp [List.count_cons, hne, ih hnd.2 ha]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem perm_of_same_mem {α : Type} [DecidableEq α] (s t : List α)
    (ns : s.Nodup) (nt : t.Nodup) (same : ∀ a, a∈s ↔ a∈t) : s.Perm t := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a∈s
  · rw [count_one_of_nodup s ns a h,count_one_of_nodup t nt a ((same a).mp h)]
  · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (fun ht => h ((same a).mpr ht))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def columnCells (x : Nat) : List ICell := [(x,0),(x,1),(x,2)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (List.cons a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem filter_mem_subsets {α : Type} (p : α → Bool) (l : List α) :
    l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    cases h : p a <;> simp [subsets,h,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def colChoices (x : Nat) : List (List ICell) :=
  (subsets (columnCells x)).filter (fun s => !s.isEmpty)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeOptions : Nat → Nat → List (List ICell)
  | 0, k => if k=0 then [[]] else []
  | w+1,k => (colChoices w).flatMap fun col =>
      if col.length+w ≤ k then (shapeOptions w (k-col.length)).map (fun s => col++s) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem columnCells_nodup (x : Nat) : (columnCells x).Nodup := by
  simp [columnCells]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem colChoice_complete (x : Nat) (s : List ICell) (nd : s.Nodup)
    (nonempty : s≠[]) (bounds : ∀ c∈s,c.1=x ∧ 0 ≤ c.2 ∧ c.2 ≤ 2) :
    ∃ c∈colChoices x, s.Perm c := by
  let col := (columnCells x).filter (fun c => decide (c∈s))
  have hperm : s.Perm col := by
    apply perm_of_same_mem s col nd ((columnCells_nodup x).sublist List.filter_sublist)
    intro a
    simp only [col,List.mem_filter,decide_eq_true_eq]
    refine ⟨fun ha => ⟨?_,ha⟩,fun h => h.2⟩
    have hb := bounds a ha
    rcases a with ⟨ax,ay⟩
    simp [columnCells] at *
    omega
  have hn : col≠[] := by intro he; have hl:=hperm.length_eq; rw [he] at hl; exact nonempty (List.length_eq_zero_iff.mp hl)
  exact ⟨col,List.mem_filter.mpr ⟨filter_mem_subsets _ _,by simp [hn]⟩,hperm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapeOptions_complete (w k : Nat) (s : List ICell) (nd : s.Nodup)
    (size : s.length=k) (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < (w:Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < w, ∃ c∈s, c.1=(j:Int)) :
    ∃ z∈shapeOptions w k, s.Perm z := by
  induction w generalizing s k with
  | zero =>
    have hs : s=[] := by
      cases s with
      | nil => rfl
      | cons a l =>
        have ha:=bounds a (by simp)
        omega
    subst s
    simp at size
    subst k
    exact ⟨[],by simp [shapeOptions],List.Perm.refl _⟩
  | succ w ih =>
    let c := s.filter (fun a => decide (a.1=(w:Int)))
    let r := s.filter (fun a => !(decide (a.1=(w:Int))))
    have p : (c++r).Perm s := List.filter_append_perm _ _
    have hc : ∀ a∈c,a.1=w ∧ 0 ≤ a.2 ∧ a.2 ≤ 2 := by
      intro a ha
      have h := List.mem_filter.mp ha
      exact ⟨of_decide_eq_true h.2,(bounds a h.1).2.2⟩
    have hn : c≠[] := by
      obtain ⟨a,ha,hax⟩ := cols w (by omega)
      have hm : a∈c := List.mem_filter.mpr ⟨ha,by simp [hax]⟩
      intro h; rw [h] at hm; simp at hm
    obtain ⟨z,hz,hp⟩ := colChoice_complete w c (nd.sublist List.filter_sublist) hn hc
    have lens := p.length_eq
    simp only [List.length_append,size] at lens
    have lz:=hp.length_eq
    have hr : ∀ a∈r,0 ≤ a.1 ∧ a.1 < (w:Int) ∧ 0 ≤ a.2 ∧ a.2 ≤ 2 := by
      intro a ha
      have hh := List.mem_filter.mp ha
      have hb := bounds a hh.1
      simp at hh
      omega
    have rc : ∀ j < w, ∃ a∈r,a.1=(j:Int) := by
      intro j hj
      obtain ⟨a,ha,hax⟩ := cols j (by omega)
      exact ⟨a,List.mem_filter.mpr ⟨ha,by simp [hax];omega⟩,hax⟩
    have minr : w ≤ r.length := by
      let rx := r.map (fun a=>a.1.toNat)
      have hcov : ∀ j∈List.range w,j∈rx := by
        intro j hj
        obtain ⟨a,ha,hax⟩ := rc j (List.mem_range.mp hj)
        exact List.mem_map.mpr ⟨a,ha,by simp [hax]⟩
      have hh := AxisForce.cover_length (List.range w) rx List.nodup_range hcov
      simpa [rx] using hh
    obtain ⟨q,hq,hqr⟩ := ih (k-z.length) r (nd.sublist List.filter_sublist) (by omega) hr rc
    refine ⟨z++q, ?_, p.symm.trans (hp.append hqr)⟩
    apply List.mem_flatMap.mpr
    refine ⟨z,hz,?_⟩
    simp only [show z.length+w ≤ k by omega,if_true]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩

end RowParity


-- Verified shared module: ConnectedCuts
namespace RowParity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def edgeB (a b : ICell) : Bool := @decide (IAdj a b) (by unfold IAdj; infer_instance)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem edgeB_true (a b : ICell) : edgeB a b=true ↔ IAdj a b := by
  unfold edgeB
  exact Iff.of_eq (@decide_eq_true_eq (IAdj a b) (by unfold IAdj; infer_instance))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mem_subsets_sublist {α : Type} (s t : List α) (h : t∈subsets s) : t.Sublist s := by
  induction s generalizing t with
  | nil => simp [subsets] at h; subst t; exact List.Sublist.slnil
  | cons a l ih =>
    simp only [subsets,List.mem_append,List.mem_map] at h
    rcases h with h|⟨q,h,rfl⟩
    · exact List.Sublist.cons a (ih t h)
    · exact List.Sublist.cons₂ a (ih q h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem walk_exit {s cut : List ICell} {a b : ICell} (w : IWalk s a b)
    (ha : a∈cut) (hb : b∉cut) :
    ∃ u∈cut, ∃ v∈s, v∉cut ∧ IAdj u v := by
  induction w with
  | nil a _ => contradiction
  | @cons a c b ham hcm adj w ih =>
    by_cases hc : c∈cut
    · exact ih hc hb
    · exact ⟨a,ha,c,hcm,hc,adj⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cutOK (s cut : List ICell) : Bool :=
  cut.isEmpty || s.all (fun v => decide (v∈cut)) ||
    cut.any (fun u => s.any (fun v => decide (v∉cut) && edgeB u v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cutOK_true (s cut : List ICell) (conn : IConnected s)
    (sub : cut.Sublist s) : cutOK s cut=true := by
  by_cases h : cut=[]
  · simp [cutOK,h]
  · by_cases hfull : ∀ v∈s,v∈cut
    · have hall : s.all (fun v=>decide (v∈cut))=true :=
        List.all_eq_true.mpr (fun v hv=>decide_eq_true (hfull v hv))
      simp [cutOK,hall]
    · have hex : ∃ v∈s,v∉cut := by
        classical
        by_cases hn : ∃ v∈s,v∉cut
        · exact hn
        · exact False.elim (hfull (fun v hv => by
            by_cases hnc : v∈cut
            · exact hnc
            · exact False.elim (hn ⟨v,hv,hnc⟩)))
      obtain ⟨b,hb,hbc⟩ := hex
      have ha : ∃ a,a∈cut := by cases cut with
        | nil => contradiction
        | cons a l => exact ⟨a,by simp⟩
      obtain ⟨a,ha⟩ := ha
      obtain ⟨u,hu,v,hv,hvc,he⟩ := walk_exit (conn a (sub.subset ha) b hb) ha hbc
      have hc : cut.any (fun u=>s.any (fun v=>decide (v∉cut) && edgeB u v))=true := by
        apply List.any_eq_true.mpr
        refine ⟨u,hu,List.any_eq_true.mpr ⟨v,hv,?_⟩⟩
        rw [show decide (v∉cut)=true from decide_eq_true hvc, (edgeB_true u v).mpr he]
        rfl
      unfold cutOK
      rw [hc]
      simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def connectedCuts (s : List ICell) : Bool := (subsets s).all (cutOK s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem connectedCuts_complete (s : List ICell) (h : IConnected s) :
    connectedCuts s=true := by
  apply List.all_eq_true.mpr
  intro cut hcut
  exact cutOK_true s cut h (mem_subsets_sublist s cut hcut)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iwalk_perm {s t : List ICell} {a b : ICell} (p : s.Perm t) (w : IWalk s a b) :
    IWalk t a b := by
  induction w with
  | nil a ha => exact IWalk.nil a (p.mem_iff.mp ha)
  | cons ha hb e w ih => exact IWalk.cons (p.mem_iff.mp ha) (p.mem_iff.mp hb) e ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iconn_perm {s t : List ICell} (p : s.Perm t) (c : IConnected s) : IConnected t := by
  intro a ha b hb
  exact iwalk_perm p (c a (p.mem_iff.mpr ha) b (p.mem_iff.mpr hb))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapes (n : Nat) : List (List ICell) :=
  (shapeOptions (n-2) n).filter (fun s=> s.any (fun c=>decide (c.2=0)) && connectedCuts s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapes_complete (n : Nat) (s : List ICell) (nd : s.Nodup) (size : s.length=n)
    (conn : IConnected s)
    (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < ((n-2:Nat):Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < n-2, ∃ c∈s,c.1=(j:Int))
    (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapes n,s.Perm z := by
  obtain ⟨z,hz,p⟩ := shapeOptions_complete (n-2) n s nd size bounds cols
  obtain ⟨c,hc,cy⟩ := zeroY
  have hc' : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,p⟩
  rw [hc',connectedCuts_complete z (iconn_perm p conn)]
  rfl

end RowParity


-- Verified shared module: Reach
namespace RowParity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover_length_cells (a b : List ICell) (na : a.Nodup) (nb : b.Nodup)
    (cov : ∀ c∈a,c∈b) : a.length ≤ b.length := by
  let f := b.filter (fun c=>decide (c∈a))
  have pp : a.Perm f := by
    apply perm_of_same_mem _ _ na (nb.sublist List.filter_sublist)
    intro c
    simp only [f,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>⟨cov c h,h⟩,fun h=>h.2⟩
  rw [pp.length_eq]
  exact List.Sublist.length_le List.filter_sublist

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reachGrow (s r : List ICell) : List ICell :=
  s.filter (fun v => decide (v∈r) || r.any (fun u => edgeB u v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reachGrow_mem (s r : List ICell) {v : ICell} (hv : v∈s) (hr : v∈r) :
    v∈reachGrow s r := List.mem_filter.mpr ⟨hv,by simp [hr]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reachGrow_strict (s r : List ICell) (conn : IConnected s)
    (rs : ∀ a∈r,a∈s) (sn : s.Nodup) (rn : r.Nodup) (rsome : ∃ a,a∈r)
    (missing : ∃ b∈s,b∉r) :
    r.length < (reachGrow s r).length := by
  obtain ⟨a,ha⟩ := rsome
  obtain ⟨b,hb,hbr⟩ := missing
  obtain ⟨u,hu,v,hv,hvr,he⟩ := walk_exit (conn a (rs a ha) b hb) ha hbr
  have hg : v∈reachGrow s r := by
    apply List.mem_filter.mpr
    refine ⟨hv,?_⟩
    have hex : r.any (fun u=>edgeB u v)=true := List.any_eq_true.mpr ⟨u,hu,(edgeB_true u v).mpr he⟩
    rw [hex]
    simp
  have cov : ∀ a∈v::r,a∈reachGrow s r := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hg
    · exact reachGrow_mem s r (rs a ha) ha
  have hl := cover_length_cells (v::r) (reachGrow s r) (List.nodup_cons.mpr ⟨hvr,rn⟩) (sn.sublist List.filter_sublist) cov
  simp at hl
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reached (s : List ICell) : Nat → List ICell
  | 0 => s.take 1
  | k+1 => reachGrow s (reached s k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reached_subset (s : List ICell) (k : Nat) : ∀ a∈reached s k,a∈s := by
  cases k with
  | zero => exact fun a h => List.mem_of_mem_take h
  | succ k => exact fun a h => (List.mem_filter.mp h).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reached_nodup (s : List ICell) (nd : s.Nodup) (k : Nat) : (reached s k).Nodup := by
  cases k with
  | zero => exact nd.sublist (List.take_sublist 1 s)
  | succ k => exact nd.sublist List.filter_sublist

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reached_mono (s : List ICell) (k : Nat) :
    ∀ a∈reached s k,a∈reached s (k+1) := by
  intro a ha
  exact reachGrow_mem s (reached s k) (reached_subset s k a ha) ha

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reached_nonempty (s : List ICell) (ne : s≠[]) (k : Nat) :
    ∃ a,a∈reached s k := by
  induction k with
  | zero =>
    cases s with
    | nil => contradiction
    | cons a l => exact ⟨a,by simp [reached]⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a,reached_mono s k a ha⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reached_complete (s : List ICell) (nd : s.Nodup) (conn : IConnected s)
    (k : Nat) : s.length ≤ k+1 → ∀ a∈s,a∈reached s k := by
  have step : ∀ j, (¬∀ a∈s,a∈reached s j) → j+1 ≤ (reached s j).length := by
    intro j
    induction j with
    | zero =>
      intro hm
      have hne : s≠[] := by intro h; subst s; simp at hm
      cases s with
      | nil => contradiction
      | cons a l => simp [reached]
    | succ j ih =>
      intro hm
      have hn : ¬∀ a∈s,a∈reached s j := fun h=>hm (fun a ha=>reached_mono s j a (h a ha))
      have hlen := ih hn
      have hex : ∃ b∈s,b∉reached s j := by
        classical
        by_cases h : ∃ b∈s,b∉reached s j
        · exact h
        · exact False.elim (hn (fun b hb=>by
            by_cases hr : b∈reached s j
            · exact hr
            · exact False.elim (h ⟨b,hb,hr⟩)))
      have hne : s≠[] := by intro h; subst s; simp at hn
      have hs := reachGrow_strict s (reached s j) conn (reached_subset s j) nd
        (reached_nodup s nd j) (reached_nonempty s hne j) hex
      change (reached s j).length < (reached s (j+1)).length at hs
      omega
  intro hk
  classical
  by_cases h : ∀ a∈s,a∈reached s k
  · exact h
  · have hlen:=step k h
    have hex : ∃ b∈s,b∉reached s k := by
      by_cases h' : ∃ b∈s,b∉reached s k
      · exact h'
      · exact False.elim (h (fun b hb=>by
          by_cases hr : b∈reached s k
          · exact hr
          · exact False.elim (h' ⟨b,hb,hr⟩)))
    obtain ⟨b,hb,hbr⟩:=hex
    have cov : ∀ a∈b::reached s k,a∈s := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hb
      · exact reached_subset s k a ha
    have hbound:=cover_length_cells (b::reached s k) s
      (List.nodup_cons.mpr ⟨hbr,reached_nodup s nd k⟩) nd cov
    simp at hbound
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def connectedReach (s : List ICell) : Bool :=
  s.all (fun a=>decide (a∈reached s s.length))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem connectedReach_complete (s : List ICell) (nd : s.Nodup) (conn : IConnected s) :
    connectedReach s=true :=
  List.all_eq_true.mpr (fun a ha=>decide_eq_true (reached_complete s nd conn s.length (by omega) a ha))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapesFast (n : Nat) : List (List ICell) :=
  (shapeOptions (n-2) n).filter (fun s=> s.any (fun c=>decide (c.2=0)) && connectedReach s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapesFast_complete (n : Nat) (s : List ICell) (nd : s.Nodup) (size : s.length=n)
    (conn : IConnected s)
    (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < ((n-2:Nat):Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < n-2, ∃ c∈s,c.1=(j:Int))
    (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapesFast n,s.Perm z := by
  obtain ⟨z,hz,p⟩ := shapeOptions_complete (n-2) n s nd size bounds cols
  obtain ⟨c,hc,cy⟩ := zeroY
  have hc' : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,p⟩
  rw [hc',connectedReach_complete z (p.nodup nd) (iconn_perm p conn)]
  rfl

end RowParity


-- Verified shared module: AdjShapes
namespace RowParity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeOptionsAdj : Nat → Nat → List (List ICell)
  | 0, k => if k=0 then [[]] else []
  | w+1,k => (colChoices w).flatMap fun col =>
      if col.length+w ≤ k then ((shapeOptionsAdj w (k-col.length)).filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map (fun s => col++s) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapeOptionsAdj_complete (w k : Nat) (s : List ICell) (nd : s.Nodup)
    (size : s.length=k) (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < (w:Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < w, ∃ c∈s, c.1=(j:Int))
    (joins : ∀ j : Nat, j+1 < w → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s) :
    ∃ z∈shapeOptionsAdj w k, s.Perm z := by
  induction w generalizing s k with
  | zero =>
    have hs : s=[] := by
      cases s with
      | nil => rfl
      | cons a l =>
        have ha:=bounds a (by simp)
        omega
    subst s
    simp at size
    subst k
    exact ⟨[],by simp [shapeOptionsAdj],List.Perm.refl _⟩
  | succ w ih =>
    let c := s.filter (fun a => decide (a.1=(w:Int)))
    let r := s.filter (fun a => !(decide (a.1=(w:Int))))
    have p : (c++r).Perm s := List.filter_append_perm _ _
    have hc : ∀ a∈c,a.1=w ∧ 0 ≤ a.2 ∧ a.2 ≤ 2 := by
      intro a ha
      have h := List.mem_filter.mp ha
      exact ⟨of_decide_eq_true h.2,(bounds a h.1).2.2⟩
    have hn : c≠[] := by
      obtain ⟨a,ha,hax⟩ := cols w (by omega)
      have hm : a∈c := List.mem_filter.mpr ⟨ha,by simp [hax]⟩
      intro h; rw [h] at hm; simp at hm
    obtain ⟨z,hz,hp⟩ := colChoice_complete w c (nd.sublist List.filter_sublist) hn hc
    have lens := p.length_eq
    simp only [List.length_append,size] at lens
    have lz:=hp.length_eq
    have hr : ∀ a∈r,0 ≤ a.1 ∧ a.1 < (w:Int) ∧ 0 ≤ a.2 ∧ a.2 ≤ 2 := by
      intro a ha
      have hh := List.mem_filter.mp ha
      have hb := bounds a hh.1
      simp at hh
      omega
    have rc : ∀ j < w, ∃ a∈r,a.1=(j:Int) := by
      intro j hj
      obtain ⟨a,ha,hax⟩ := cols j (by omega)
      exact ⟨a,List.mem_filter.mpr ⟨ha,by simp [hax];omega⟩,hax⟩
    have minr : w ≤ r.length := by
      let rx := r.map (fun a=>a.1.toNat)
      have hcov : ∀ j∈List.range w,j∈rx := by
        intro j hj
        obtain ⟨a,ha,hax⟩ := rc j (List.mem_range.mp hj)
        exact List.mem_map.mpr ⟨a,ha,by simp [hax]⟩
      have hh := AxisForce.cover_length (List.range w) rx List.nodup_range hcov
      simpa [rx] using hh
    have rjoin : ∀ j : Nat, j+1 < w → ∃ y : Int, ((j:Int),y)∈r ∧ (((j+1:Nat):Int),y)∈r := by
      intro j hj
      obtain ⟨y,h1,h2⟩ := joins j (by omega)
      refine ⟨y,List.mem_filter.mpr ⟨h1,?_⟩,List.mem_filter.mpr ⟨h2,?_⟩⟩ <;> simp <;> omega
    obtain ⟨q,hq,hqr⟩ := ih (k-z.length) r (nd.sublist List.filter_sublist) (by omega) hr rc rjoin
    refine ⟨z++q, ?_, p.symm.trans (hp.append hqr)⟩
    apply List.mem_flatMap.mpr
    refine ⟨z,hz,?_⟩
    simp only [show z.length+w ≤ k by omega,if_true]
    apply List.mem_map.mpr
    refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,rfl⟩
    by_cases hw : w=0
    · simp [hw]
    · obtain ⟨y,h1,h2⟩ := joins (w-1) (by omega)
      have h2' : ((w:Int),y)∈s := by
        have he : w-1+1=w := by omega
        rw [he] at h2
        exact h2
      have hz' : ((w:Int),y)∈z := hp.mem_iff.mp (List.mem_filter.mpr ⟨h2',by simp⟩)
      have hq' : (((w-1:Nat):Int),y)∈q := hqr.mem_iff.mp (List.mem_filter.mpr ⟨h1,by simp;omega⟩)
      have ex : z.any (fun a=>q.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2)))=true :=
        List.any_eq_true.mpr ⟨_,hz',List.any_eq_true.mpr ⟨_,hq',by simp⟩⟩
      rw [ex]
      simp


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iwalk_horiz_cross (s : List ICell) (u v : ICell) (w : IWalk s u v)
    (j : Int) (lo : u.1 ≤ j) (hi : j < v.1) : ∃ y, (j,y)∈s ∧ (j+1,y)∈s := by
  induction w with
  | nil a hm => omega
  | @cons a b c ham hbm adj w ih =>
    by_cases hbx : b.1 ≤ j
    · exact ih hbx hi
    · unfold IAdj at adj
      have ha : a.1=j := by omega
      have hb : b.1=j+1 := by omega
      have hy : a.2=b.2 := by omega
      exact ⟨a.2,by simpa [←ha] using ham,by simpa [←hb,hy] using hbm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapesAdj (n : Nat) : List (List ICell) :=
  (shapeOptionsAdj (n-2) n).filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapesAdj_complete (n : Nat) (s : List ICell) (nd : s.Nodup) (size : s.length=n)
    (conn : IConnected s)
    (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < ((n-2:Nat):Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < n-2, ∃ c∈s,c.1=(j:Int))
    (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapesAdj n,s.Perm z := by
  have joins : ∀ j : Nat,j+1 < n-2 → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s := by
    intro j hj
    obtain ⟨a,ha,hax⟩ := cols j (by omega)
    obtain ⟨b,hb,hbx⟩ := cols (j+1) hj
    obtain ⟨y,h1,h2⟩ := iwalk_horiz_cross s a b (conn a ha b hb) j (by omega) (by omega)
    exact ⟨y,h1,by simpa using h2⟩
  obtain ⟨z,hz,p⟩ := shapeOptionsAdj_complete (n-2) n s nd size bounds cols joins
  obtain ⟨c,hc,cy⟩ := zeroY
  have hc' : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,p⟩
  rw [hc',connectedReach_complete z (p.nodup nd) (iconn_perm p conn)]
  rfl
end RowParity


-- Verified shared module: CachedShapes
namespace RowParity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeOptionsCached : Nat → Nat → List (List ICell)
  | 0,k => if k=0 then [[]] else []
  | w+1,k => if k < w+1 then [] else
    let a := shapeOptionsCached w (k-1)
    let b := shapeOptionsCached w (k-2)
    let c := shapeOptionsCached w (k-3)
    (colChoices w).flatMap fun col =>
      if col.length+w ≤ k then
        let tails := if col.length=1 then a else if col.length=2 then b else c
        (tails.filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map (fun s=>col++s)
      else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem colChoice_len (x : Nat) (c : List ICell) (h : c∈colChoices x) :
    1 ≤ c.length ∧ c.length ≤ 3 := by
  have h0:=List.mem_filter.mp h
  have h1:=mem_subsets_sublist (columnCells x) c h0.1
  have h2:=h1.length_le
  have h3 : c≠[] := by
    intro he; rw [he] at h0; simp at h0
  simp [columnCells] at h2
  exact ⟨List.length_pos_iff.mpr h3,h2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cached_eq (w k : Nat) : shapeOptionsCached w k=shapeOptionsAdj w k := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    simp only [shapeOptionsCached,shapeOptionsAdj]
    by_cases h : k < w+1
    · rw [if_pos h]
      symm
      apply List.flatMap_eq_nil_iff.mpr
      intro col hc
      have hlen := (colChoice_len w col hc).1
      rw [if_neg (by omega : ¬col.length+w ≤ k)]
    · rw [if_neg h]
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro col hc
      by_cases hk : col.length+w ≤ k
      · simp only [hk,if_true]
        have hl := colChoice_len w col hc
        by_cases h1 : col.length=1
        · simp [h1,ih]
        · by_cases h2 : col.length=2
          · simp [h1,h2,ih]
          · have h3 : col.length=3 := by omega
            simp [h3,ih]
      · simp [hk]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapesCached (n : Nat) : List (List ICell) :=
  (shapeOptionsCached (n-2) n).filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapesCached_eq (n : Nat) : shapesCached n=shapesAdj n := by
  simp [shapesCached,shapesAdj,cached_eq]

end RowParity


-- Verified shared module: DPShapes
namespace RowParity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev ThreeShapes := List (List ICell) × List (List ICell) × List (List ICell)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def appendColumn (w : Nat) (tails : List (List ICell)) (col : List ICell) : List (List ICell) :=
  (tails.filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map
    (fun s=>col++s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dpStep (w e : Nat) (prev : ThreeShapes) : List (List ICell) :=
  (colChoices w).flatMap fun col =>
    if col.length ≤ e+1 then
      let d := e+1-col.length
      appendColumn w (if d=0 then prev.1 else if d=1 then prev.2.1 else prev.2.2) col
    else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeDP : Nat → ThreeShapes
  | 0 => ([[]],[],[])
  | w+1 =>
    let p := shapeDP w
    (dpStep w 0 p,dpStep w 1 p,dpStep w 2 p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dp_correct (w : Nat) :
    (shapeDP w).1=shapeOptionsAdj w w ∧
    (shapeDP w).2.1=shapeOptionsAdj w (w+1) ∧
    (shapeDP w).2.2=shapeOptionsAdj w (w+2) := by
  induction w with
  | zero => simp [shapeDP,shapeOptionsAdj]
  | succ w ih =>
    rcases ih with ⟨h0,h1,h2⟩
    have step (e : Nat) (he : e ≤ 2) :
        dpStep w e (shapeDP w)=shapeOptionsAdj (w+1) (w+1+e) := by
      simp only [dpStep,shapeOptionsAdj]
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro col hc
      have hl:=colChoice_len w col hc
      by_cases h : col.length ≤ e+1
      · simp only [h,if_true,show col.length+w ≤ w+1+e by omega]
        let d := e+1-col.length
        have hd : d ≤ 2 := by dsimp [d] <;> omega
        have hk : w+1+e-col.length=w+d := by dsimp [d] <;> omega
        rw [hk]
        change appendColumn w (if d=0 then (shapeDP w).1 else if d=1 then (shapeDP w).2.1 else (shapeDP w).2.2) col =
          appendColumn w (shapeOptionsAdj w (w+d)) col
        have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases hd' with h|h|h <;> simp [h,h0,h1,h2]
      · simp [h,show ¬col.length+w ≤ w+1+e by omega]
    exact ⟨step 0 (by decide),step 1 (by decide),step 2 (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapesDP (n : Nat) : List (List ICell) :=
  (shapeDP (n-2)).2.2 |>.filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapesDP_eq (n : Nat) (hn : 2 ≤ n) : shapesDP n=shapesAdj n := by
  unfold shapesDP shapesAdj
  rw [(dp_correct (n-2)).2.2]
  have he : n-2+2=n := by omega
  rw [he]
end RowParity


-- Verified shared module: FiniteCover
namespace FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def search [DecidableEq α] (cs : List (List α)) : Nat → List α → Bool
  | 0, rem => rem.isEmpty
  | _+1, [] => true
  | k+1, x::xs =>
     cs.any fun c => decide (x ∈ c) &&
       c.all (fun a => decide (a ∈ x::xs)) &&
       search cs k ((x::xs).filter (fun a => decide (a ∉ c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extract {α : Type u} (t : α) (ts : List α) (ht : t∈ts) : ∃ rest, ts.Perm (t::rest) ∧ ∀ a∈rest, a∈ts := by
  induction ts with
  | nil => simp at ht
  | cons a l ih =>
    rcases List.mem_cons.mp ht with h|h
    · subst a; exact ⟨l, List.Perm.refl _, fun b hb => List.mem_cons_of_mem _ hb⟩
    · obtain ⟨r,p,qr⟩ := ih h
      refine ⟨a::r,(p.cons a).trans (List.Perm.swap t a r), ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with e|e
      · simp [e]
      · exact List.mem_cons_of_mem _ (qr b e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem search_complete [DecidableEq α] (cs : List (List α)) (fuel : Nat)
    (rem : List α) (ts : List (List α))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem) (lt : ts.length ≤ fuel)
    (cand : ∀ t∈ts, ∃ c∈cs, t.Perm c) :
    search cs fuel rem = true := by
  induction fuel generalizing rem ts with
  | zero =>
    have h : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst ts
    have he : rem = [] := List.length_eq_zero_iff.mp (by simpa using cov.length_eq.symm)
    subst rem
    rfl
  | succ k ih =>
    cases rem with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ ts.flatten := cov.mem_iff.mpr (by simp)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, pc⟩ := cand t ht
      obtain ⟨rest, prest, hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have hcc : ∀ a∈c, a ∈ x::xs := by
        intro a ha
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,pc.mem_iff.mpr ha⟩)
      have filterLeft : t.filter (fun a => decide (a ∉ c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [pc.mem_iff.mp ha]
      have filterRight : rest.flatten.filter (fun a => decide (a ∉ c)) = rest.flatten := by
        apply List.filter_eq_self.mpr
        intro a ha
        apply decide_eq_true
        intro hac
        exact disj.2.2 a (pc.mem_iff.mpr hac) a ha rfl
      have pp := (p.symm.trans cov).filter (fun a => decide (a ∉ c))
      rw [List.filter_append,filterLeft,filterRight,List.nil_append] at pp
      have hlen := prest.length_eq
      simp only [List.length_cons] at hlen
      have hrec := ih _ _ (nr.sublist List.filter_sublist) pp (by omega)
        (fun a ha => cand a (hrest a ha))
      simp only [search,List.any_eq_true]
      refine ⟨c,hc,?_⟩
      have hall : c.all (fun a => decide (a ∈ x::xs)) = true := List.all_eq_true.mpr (fun a ha => decide_eq_true (hcc a ha))
      rw [show decide (x∈c)=true from decide_eq_true (pc.mem_iff.mp hxt), hall, hrec]
      rfl

end FiniteCover


-- Verified shared module: FinitePlacements
namespace RowParity
open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def iboard (n : Nat) : List ICell := (square n).map asInt

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def placements (n : Nat) : List FullPlacement :=
  [false,true].flatMap fun sw =>
    [false,true].flatMap fun fx =>
      [false,true].flatMap fun fy =>
        (List.range n).flatMap fun (x : Nat) =>
          (List.range n).map fun (y : Nat) => ⟨sw,⟨fx,fy,(x:Int),(y:Int)⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def candidates (n : Nat) (s : List ICell) : List (List ICell) :=
  ((placements n).map (fun p => s.map p.act)).filter
    (fun c => c.all fun a => decide (0 ≤ a.1 ∧ a.1 < n ∧ 0 ≤ a.2 ∧ a.2 < n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem placement_mem (n : Nat) (p : FullPlacement)
    (hx : 0 ≤ p.axis.tx ∧ p.axis.tx < n) (hy : 0 ≤ p.axis.ty ∧ p.axis.ty < n) :
    p∈placements n := by
  unfold placements
  rcases p with ⟨sw,⟨fx,fy,tx,ty⟩⟩
  simp only at hx hy
  apply List.mem_flatMap.mpr
  refine ⟨sw,by cases sw <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fx,by cases fx <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fy,by cases fy <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨tx.toNat,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  exact ⟨ty.toNat,List.mem_range.mpr (by omega),by simp [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iboard_bound (n : Nat) (a : ICell) (h : a∈iboard n) :
    0 ≤ a.1 ∧ a.1 < n ∧ 0 ≤ a.2 ∧ a.2 < n := by
  obtain ⟨b,hb,hba⟩ := List.mem_map.mp h
  subst a
  obtain ⟨x,hx,hxb⟩ := List.mem_flatMap.mp hb
  obtain ⟨y,hy,hyb⟩ := List.mem_map.mp hxb
  subst b
  simp [asInt] at *
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem candidate_mem (n : Nat) (s : List ICell) (p : FullPlacement)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (inside : ∀ a∈s.map p.act,a∈iboard n) :
    s.map p.act ∈ candidates n s := by
  obtain ⟨a,ha,hax⟩ := zeroX
  obtain ⟨b,hb,hby⟩ := zeroY
  have ba := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have bb := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have hx : 0 ≤ p.axis.tx ∧ p.axis.tx < n := by
    cases h : p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
  have hy : 0 ≤ p.axis.ty ∧ p.axis.ty < n := by
    cases h : p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,placement_mem n p hx hy,rfl⟩,
      List.all_eq_true.mpr fun a ha => decide_eq_true (iboard_bound n a (inside a ha))⟩

end RowParity

namespace RowParity
open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tiling_implies_search (n : Nat) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nd : (iboard n).Nodup)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    search (candidates n s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap,Function.comp_def] using partition.map asInt
  apply search_complete _ _ _ ts nd cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidate_mem n s (place t) zeroX zeroY ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
end RowParity


-- Verified shared module: BoardNodup
namespace RowParity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_nodup (x : Nat) (ys : List Nat) (nd : ys.Nodup) :
    (ys.map (fun y=> (x,y))).Nodup := by
  exact List.Pairwise.map _ (fun a b h he=>h (congrArg Prod.snd he)) nd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rect_nodup (xs ys : List Nat) (nx : xs.Nodup) (ny : ys.Nodup) :
    (xs.flatMap (fun x=>ys.map (fun y=>(x,y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hnx:=List.nodup_cons.mp nx
    simp only [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨row_nodup x ys ny, ih hnx.2, ?_⟩
    intro a ha b hb hEq
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
    obtain ⟨xx,hxx,hxb⟩:=List.mem_flatMap.mp hb
    obtain ⟨yy,hyy,rfl⟩:=List.mem_map.mp hxb
    have hh : x=xx := congrArg Prod.fst hEq
    exact hnx.1 (hh ▸ hxx)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem iboard_nodup (n : Nat) : (iboard n).Nodup := by
  unfold iboard square
  refine List.Pairwise.map asInt ?_ (rect_nodup _ _ List.nodup_range List.nodup_range)
  · intro a b h he
    apply h
    exact Prod.ext (by have hh:=congrArg Prod.fst he; simp [asInt] at hh <;> omega)
      (by have hh:=congrArg Prod.snd he; simp [asInt] at hh <;> omega)

end RowParity


-- Verified shared module: BoxPlacements
namespace RowParity
open FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def maxCoord (f : ICell→Int) : List ICell→Nat
  | [] => 0
  | a::s => max (f a).toNat (maxCoord f s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem maxCoord_bound (f : ICell→Int) (s : List ICell) (a : ICell) (ha : a∈s) :
    f a ≤ (maxCoord f s:Int) := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    simp only [maxCoord]
    rcases List.mem_cons.mp ha with rfl|ha
    · have h : f a ≤ (f a).toNat := by omega
      have hm := Nat.le_max_left (f a).toNat (maxCoord f s)
      omega
    · have hh := ih ha
      have hm := Nat.le_max_right (f b).toNat (maxCoord f s)
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem maxCoord_attained (f : ICell→Int) (s : List ICell) (ne : s≠[])
    (nn : ∀ a∈s,0 ≤ f a) : ∃ a∈s,f a=(maxCoord f s:Int) := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases h : s=[]
    · subst s
      refine ⟨a,by simp,?_⟩
      have ha:=nn a (by simp)
      simp [maxCoord,Int.toNat_of_nonneg ha]
    · obtain ⟨b,hb,hmax⟩ := ih h (fun b hb=>nn b (by simp [hb]))
      by_cases hle : (f a).toNat ≤ maxCoord f s
      · refine ⟨b,by simp [hb],?_⟩
        simp [maxCoord,Nat.max_eq_right hle,hmax]
      · refine ⟨a,by simp,?_⟩
        have ha:=nn a (by simp)
        have hr : maxCoord f s ≤ (f a).toNat := by omega
        simp [maxCoord,Nat.max_eq_left hr,Int.toNat_of_nonneg ha]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def boxOffsets (n w : Nat) (flip : Bool) : List Int :=
  (List.range (n-w)).map fun t=>((if flip then t+w else t):Nat)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem boxOffset_mem (n w : Nat) (flip : Bool) (t : Int)
    (h0 : 0 ≤ (if flip then -(0:Int) else 0)+t ∧ (if flip then -(0:Int) else 0)+t < n)
    (hw : 0 ≤ (if flip then -(w:Int) else w)+t ∧ (if flip then -(w:Int) else w)+t < n) :
    t∈boxOffsets n w flip := by
  cases flip
  · simp [boxOffsets] at *
    exact ⟨t.toNat,by omega,by omega⟩
  · simp [boxOffsets] at *
    exact ⟨(t-(w:Int)).toNat,by omega,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def boxPlacements (n a b : Nat) : List FullPlacement :=
  [false,true].flatMap fun sw =>
    [false,true].flatMap fun fx =>
      [false,true].flatMap fun fy =>
        (boxOffsets n (if sw then b else a) fx).flatMap fun x =>
          (boxOffsets n (if sw then a else b) fy).map fun y=>⟨sw,⟨fx,fy,x,y⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def candidatesBox (n : Nat) (s : List ICell) : List (List ICell) :=
  (boxPlacements n (maxCoord Prod.fst s) (maxCoord Prod.snd s)).map (fun p=>s.map p.act)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem candidateBox_mem (n : Nat) (s : List ICell) (p : FullPlacement)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nonneg : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2)
    (inside : ∀ a∈s.map p.act,a∈iboard n) :
    s.map p.act∈candidatesBox n s := by
  obtain ⟨a,ha,hax⟩ := zeroX
  obtain ⟨b,hb,hby⟩ := zeroY
  have ne : s≠[] := by intro h; rw [h] at ha; simp at ha
  obtain ⟨c,hc,hcx⟩ := maxCoord_attained Prod.fst s ne (fun a ha=>(nonneg a ha).1)
  obtain ⟨d,hd,hdy⟩ := maxCoord_attained Prod.snd s ne (fun a ha=>(nonneg a ha).2)
  have ba := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have bb := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have bc := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have bd := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
  have hx : p.axis.tx∈boxOffsets n (if p.swap then maxCoord Prod.snd s else maxCoord Prod.fst s) p.axis.flipX := by
    apply boxOffset_mem
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hcx,hdy] at bc bd ⊢
      · exact ⟨bc.1,bc.2.1⟩
      · exact ⟨bd.1,bd.2.1⟩
  have hy : p.axis.ty∈boxOffsets n (if p.swap then maxCoord Prod.fst s else maxCoord Prod.snd s) p.axis.flipY := by
    apply boxOffset_mem
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hcx,hdy] at bc bd ⊢
      · exact bd.2.2
      · exact bc.2.2
  apply List.mem_map.mpr
  refine ⟨p,?_,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.swap,by cases p.swap <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.axis.flipX,by cases p.axis.flipX <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.axis.flipY,by cases p.axis.flipY <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.axis.tx,hx,?_⟩
  apply List.mem_map.mpr
  exact ⟨p.axis.ty,hy,by cases p; cases ‹AxisPlacement›; rfl⟩

end RowParity


-- Verified shared module: MinCover
namespace FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def options [DecidableEq α] (cs : List (List α)) (rem : List α) (x : α) :
    List (List α) := cs.filter fun c => decide (x∈c) && c.all (fun a=>decide (a∈rem))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pickPivot [DecidableEq α] (cs : List (List α)) (rem : List α) (x : α) : List α → α
  | [] => x
  | y::ys =>
      let z := pickPivot cs rem y ys
      if (options cs rem x).length ≤ (options cs rem z).length then x else z

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pivot_mem [DecidableEq α] (cs : List (List α)) (rem : List α) (x : α) (xs : List α) :
    pickPivot cs rem x xs ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp [pickPivot]
  | cons y ys ih =>
    simp only [pickPivot]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def searchMin [DecidableEq α] (cs : List (List α)) : Nat → List α → Bool
  | 0, rem => rem.isEmpty
  | _+1, [] => true
  | k+1, x::xs =>
    let rem := x::xs
    let pivot := pickPivot cs rem x xs
    (options cs rem pivot).any fun c => searchMin cs k (rem.filter (fun a=>decide (a∉c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem searchMin_complete [DecidableEq α] (cs : List (List α)) (fuel : Nat)
    (rem : List α) (ts : List (List α))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem) (lt : ts.length ≤ fuel)
    (cand : ∀ t∈ts, ∃ c∈cs, t.Perm c) :
    searchMin cs fuel rem = true := by
  induction fuel generalizing rem ts with
  | zero =>
    have h : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst ts
    have he : rem = [] := List.length_eq_zero_iff.mp (by simpa using cov.length_eq.symm)
    subst rem
    rfl
  | succ k ih =>
    cases rem with
    | nil => rfl
    | cons x xs =>
      let a := pickPivot cs (x::xs) x xs
      have hx : a∈ts.flatten := cov.mem_iff.mpr (pivot_mem cs (x::xs) x xs)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, pc⟩ := cand t ht
      obtain ⟨rest, prest, hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have hcc : ∀ b∈c, b ∈ x::xs := by
        intro b hb
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,pc.mem_iff.mpr hb⟩)
      have filterLeft : t.filter (fun b => decide (b ∉ c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp [pc.mem_iff.mp hb]
      have filterRight : rest.flatten.filter (fun b => decide (b ∉ c)) = rest.flatten := by
        apply List.filter_eq_self.mpr
        intro b hb
        apply decide_eq_true
        intro hbc
        exact disj.2.2 b (pc.mem_iff.mpr hbc) b hb rfl
      have pp := (p.symm.trans cov).filter (fun b => decide (b ∉ c))
      rw [List.filter_append,filterLeft,filterRight,List.nil_append] at pp
      have hlen := prest.length_eq
      simp only [List.length_cons] at hlen
      have hrec := ih _ _ (nr.sublist List.filter_sublist) pp (by omega)
        (fun b hb => cand b (hrest b hb))
      change (options cs (x::xs) a).any _=true
      apply List.any_eq_true.mpr
      refine ⟨c,?_,hrec⟩
      apply List.mem_filter.mpr
      exact ⟨hc,by rw [show decide (a∈c)=true from decide_eq_true (pc.mem_iff.mp hxt),
        List.all_eq_true.mpr (fun b hb=>decide_eq_true (hcc b hb))]; rfl⟩

end FiniteCover
namespace RowParity
open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tiling_implies_searchMin (n : Nat) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nd : (iboard n).Nodup)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    searchMin (candidates n s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap,Function.comp_def] using partition.map asInt
  apply searchMin_complete _ _ _ ts nd cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidate_mem n s (place t) zeroX zeroY ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
end RowParity


-- Verified shared module: BoxSearch
namespace RowParity
open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tiling_implies_boxSearch (n : Nat) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nonneg : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    searchMin (candidatesBox n s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap,Function.comp_def] using partition.map asInt
  apply searchMin_complete _ _ _ ts (iboard_nodup n) cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidateBox_mem n s (place t) zeroX zeroY nonneg ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
end RowParity


-- Verified shared module: BoxBridge
namespace RowParity
open FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_box_width_two (n : Nat) (hn : 3 ≤ n)
    (checked : (shapesDP n).all (fun s=> !(searchMin (candidatesBox n s) n (iboard n)))=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1 < (n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesAdj_complete n z nd sz co bd cols zy
  have hs' : s∈shapesDP n := by simpa [shapesDP_eq n (by omega)] using hs
  have hz : ∃ a∈s,a.1=0 := by
    obtain ⟨a,ha,hax⟩ := cols 0 (by omega)
    exact ⟨a,p.mem_iff.mp ha,by simpa using hax⟩
  obtain ⟨b,hb,hby⟩ := zy
  have hy : ∃ b∈s,b.2=0 := ⟨b,p.mem_iff.mp hb,hby⟩
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  have nonneg : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2 := by
    intro a ha
    have hh:=bd a (p.mem_iff.mpr ha)
    exact ⟨hh.1,hh.2.2.1⟩
  have win := tiling_implies_boxSearch n s hz hy nonneg tiles cells
    (fun t=>(place t).shiftSourceY k) len partition actual
  have lost := List.all_eq_true.mp checked s hs'
  rw [win] at lost
  simp at lost

end RowParity


-- Verified shared module: TreeCover
namespace FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
inductive RejectTree (α : Type) where
  | node (pivot : α) (kids : List (RejectTree α))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkTree [DecidableEq α] (cs : List (List α)) : Nat → List α → RejectTree α → Bool
  | 0, _, _ => false
  | k+1, rem, .node a kids =>
    let opts := options cs rem a
    decide (a∈rem) && decide (opts.length=kids.length) &&
      (opts.zip kids).all (fun (c,tree)=> checkTree cs k (rem.filter (fun b=>decide (b∉c))) tree)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem zip_cover_left (cs : List α) (ts : List β) (len : cs.length=ts.length)
    (c : α) (hc : c∈cs) : ∃ t, (c,t)∈cs.zip ts := by
  induction cs generalizing ts with
  | nil => simp at hc
  | cons a s ih =>
    cases ts with
    | nil => simp at len
    | cons b t =>
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨b,by simp⟩
      · have hl : s.length=t.length := by simpa using len
        obtain ⟨v,hv⟩:=ih t hl hc
        exact ⟨v,by simp [hv]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkTree_reject [DecidableEq α] (cs : List (List α)) (fuel : Nat)
    (rem : List α) (tree : RejectTree α) (ts : List (List α))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem)
    (cand : ∀ t∈ts, ∃ c∈cs, t.Perm c)
    (checked : checkTree cs fuel rem tree=true) : False := by
  induction fuel generalizing rem tree ts with
  | zero => simp [checkTree] at checked
  | succ k ih =>
    cases tree with
    | node a kids =>
      let opts := options cs rem a
      change (decide (a∈rem) && decide (opts.length=kids.length) &&
        (opts.zip kids).all (fun (c,tree)=> checkTree cs k (rem.filter (fun b=>decide (b∉c))) tree))=true at checked
      have h := Bool.and_eq_true_iff.mp checked
      have ha := Bool.and_eq_true_iff.mp h.1
      have hx : a∈ts.flatten := cov.mem_iff.mpr (of_decide_eq_true ha.1)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, pc⟩ := cand t ht
      obtain ⟨rest, prest, hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have hcc : ∀ b∈c,b∈rem := by
        intro b hb
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,pc.mem_iff.mpr hb⟩)
      have optmem : c∈opts := by
        apply List.mem_filter.mpr
        exact ⟨hc,by rw [show decide (a∈c)=true from decide_eq_true (pc.mem_iff.mp hxt),
          List.all_eq_true.mpr (fun b hb=>decide_eq_true (hcc b hb))]; rfl⟩
      obtain ⟨kid,hkid⟩ := zip_cover_left opts kids (of_decide_eq_true ha.2) c optmem
      have hrec := List.all_eq_true.mp h.2 (c,kid) hkid
      have filterLeft : t.filter (fun b=>decide (b∉c))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp [pc.mem_iff.mp hb]
      have filterRight : rest.flatten.filter (fun b=>decide (b∉c))=rest.flatten := by
        apply List.filter_eq_self.mpr
        intro b hb
        apply decide_eq_true
        intro hbc
        exact disj.2.2 b (pc.mem_iff.mpr hbc) b hb rfl
      have pp := (p.symm.trans cov).filter (fun b=>decide (b∉c))
      rw [List.filter_append,filterLeft,filterRight,List.nil_append] at pp
      exact ih _ kid rest (nr.sublist List.filter_sublist) pp
        (fun b hb=>cand b (hrest b hb)) hrec

end FiniteCover
namespace RowParity
open FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem boxTree_reject_tiling (n : Nat) (s : List ICell) (tree : RejectTree ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nn : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2)
    (checked : checkTree (candidatesBox n s) n (iboard n) tree=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap,Function.comp_def] using partition.map asInt
  refine checkTree_reject _ _ _ _ ts (iboard_nodup n) cov ?_ checked
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidateBox_mem n s (place t) zeroX zeroY nn ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
end RowParity


-- Verified shared module: MaskCover
namespace FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def maskOf : List Nat → Nat
  | [] => 0
  | a::s => 2^a ||| maskOf s

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_bit (s : List Nat) (a : Nat) : (maskOf s).testBit a=true ↔ a∈s := by
  induction s with
  | nil => simp [maskOf]
  | cons b s ih =>
    simp only [maskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact ⟨fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr,fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_perm {s t : List Nat} (p : s.Perm t) : maskOf s=maskOf t := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hs : (maskOf s).testBit i <;> cases ht : (maskOf t).testBit i <;> try rfl
  · have h := p.mem_iff.mpr ((mask_bit t i).mp ht)
    rw [(mask_bit s i).mpr h] at hs
    contradiction
  · have h := p.mem_iff.mp ((mask_bit s i).mp hs)
    rw [(mask_bit t i).mpr h] at ht
    contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_subset {s t : List Nat} (h : ∀ a∈s,a∈t) :
    maskOf s &&& maskOf t = maskOf s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hs : (maskOf s).testBit i
  · rfl
  · have ht := (mask_bit t i).mpr (h i ((mask_bit s i).mp hs))
    rw [ht]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_remove {s t u : List Nat} (p : (s++t).Perm u)
    (disj : ∀ a∈s, a∉t) : maskOf u ^^^ maskOf s = maskOf t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hs : i∈s
  · have ht : i∉t := disj i hs
    have hu : i∈u := p.mem_iff.mp (by simp [hs])
    rw [(mask_bit u i).mpr hu,(mask_bit s i).mpr hs]
    cases hh : (maskOf t).testBit i
    · rfl
    · exact False.elim (ht ((mask_bit t i).mp hh))
  · cases hsb : (maskOf s).testBit i
    · simp only [Bool.xor_false]
      cases hu : (maskOf u).testBit i <;> cases ht : (maskOf t).testBit i <;> try rfl
      · have hb := p.mem_iff.mp (List.mem_append_right s ((mask_bit t i).mp ht))
        rw [(mask_bit u i).mpr hb] at hu
        contradiction
      · have hb := List.mem_append.mp (p.mem_iff.mpr ((mask_bit u i).mp hu))
        have hc := hb.resolve_left hs
        rw [(mask_bit t i).mpr hc] at ht
        contradiction
    · exact False.elim (hs ((mask_bit s i).mp hsb))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def maskOptions (cs : List Nat) (rem pivot : Nat) : List Nat :=
  cs.filter (fun c=> c.testBit pivot && decide (c &&& rem=c))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkMask (cs : List Nat) : Nat → Nat → RejectTree Nat → Bool
  | 0, _, _ => false
  | k+1, rem, .node a kids =>
    let opts := maskOptions cs rem a
    rem.testBit a && decide (opts.length=kids.length) &&
      (opts.zip kids).all (fun (c,tree)=>checkMask cs k (rem ^^^ c) tree)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkMask_reject (cs : List Nat) (fuel : Nat)
    (rem : List Nat) (tree : RejectTree Nat) (ts : List (List Nat))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem)
    (cand : ∀ t∈ts, maskOf t∈cs)
    (checked : checkMask cs fuel (maskOf rem) tree=true) : False := by
  induction fuel generalizing rem tree ts with
  | zero => simp [checkMask] at checked
  | succ k ih =>
    cases tree with
    | node a kids =>
      let opts := maskOptions cs (maskOf rem) a
      change ((maskOf rem).testBit a && decide (opts.length=kids.length) &&
        (opts.zip kids).all (fun (c,tree)=>checkMask cs k (maskOf rem ^^^ c) tree))=true at checked
      have h := Bool.and_eq_true_iff.mp checked
      have ha := Bool.and_eq_true_iff.mp h.1
      have hx : a∈ts.flatten := cov.mem_iff.mpr ((mask_bit rem a).mp ha.1)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨rest,prest,hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have pp := p.symm.trans cov
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have subt : ∀ b∈t,b∈rem := by
        intro b hb
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,hb⟩)
      have optmem : maskOf t∈opts := by
        apply List.mem_filter.mpr
        exact ⟨cand t ht,by rw [(mask_bit t a).mpr hxt,mask_subset subt];simp⟩
      obtain ⟨kid,hkid⟩ := zip_cover_left opts kids (of_decide_eq_true ha.2) (maskOf t) optmem
      have hrec := List.all_eq_true.mp h.2 (maskOf t,kid) hkid
      have hd : ∀ b∈t,b∉rest.flatten := by
        intro b hb hh
        exact disj.2.2 b hb b hh rfl
      have hrem : maskOf rem ^^^ maskOf t=maskOf rest.flatten := mask_remove pp hd
      change checkMask cs k (maskOf rem ^^^ maskOf t) kid=true at hrec
      rw [hrem] at hrec
      exact ih _ kid rest disj.2.1 (List.Perm.refl _) (fun b hb=>cand b (hrest b hb)) hrec

end FiniteCover


-- Verified shared module: MaskBridge
namespace RowParity
open FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cellId (n : Nat) (a : ICell) : Nat := n*a.1.toNat+a.2.toNat

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cellId_inj_on_board (n : Nat) {a b : ICell} (ha : a∈iboard n) (hb : b∈iboard n)
    (e : cellId n a=cellId n b) : a=b := by
  have ba := iboard_bound n a ha
  have bb := iboard_bound n b hb
  have hay : a.2.toNat < n := by omega
  have hby : b.2.toNat < n := by omega
  unfold cellId at e
  have hx : a.1.toNat=b.1.toNat := by
    by_cases h : a.1.toNat=b.1.toNat
    · exact h
    · by_cases hlt : a.1.toNat < b.1.toNat
      · have hh : n*(a.1.toNat+1) ≤ n*b.1.toNat := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
      · have hh : n*(b.1.toNat+1) ≤ n*a.1.toNat := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
  rw [hx] at e
  apply Prod.ext <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem id_nodup (n : Nat) (s : List ICell) (nd : s.Nodup)
    (inside : ∀ a∈s,a∈iboard n) : (s.map (cellId n)).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hh:=List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      have hab := cellId_inj_on_board n (inside b (by simp [hb])) (inside a (by simp)) he
      exact hh.1 (hab ▸ hb)
    · exact ih hh.2 (fun b hb=>inside b (by simp [hb]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dedupMasks : List Nat → List Nat
  | [] => []
  | a::l => if a∈l then dedupMasks l else a::dedupMasks l

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dedupMasks_mem (a : Nat) (l : List Nat) : a∈dedupMasks l ↔ a∈l := by
  induction l with
  | nil => simp [dedupMasks]
  | cons b l ih =>
    by_cases h : b∈l
    · simp [dedupMasks,h,ih]
      intro e; rw [e]; exact h
    · simp [dedupMasks,h,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def boardIds (n : Nat) : List Nat := (iboard n).map (cellId n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def candidateMasks (n : Nat) (s : List ICell) : List Nat :=
  dedupMasks ((candidatesBox n s).map (fun c=>maskOf (c.map (cellId n))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem maskTree_reject_tiling (n : Nat) (s : List ICell) (tree : RejectTree Nat)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nn : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2)
    (checked : checkMask (candidateMasks n s) n (maskOf (boardIds n)) tree=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap,Function.comp_def] using partition.map asInt
  let ids := ts.map (fun l=>l.map (cellId n))
  have ci : ids.flatten.Perm (boardIds n) := by
    simpa [ids,boardIds,List.map_flatMap,List.flatMap] using cov.map (cellId n)
  refine checkMask_reject _ _ _ _ ids (id_nodup n _ (iboard_nodup n) (fun _ h=>h)) ci ?_ checked
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  have cp := copies t ht
  have cand : s.map (place t).act∈candidatesBox n s :=
    candidateBox_mem n s (place t) zeroX zeroY nn (fun a ha=>cov.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩))
  unfold candidateMasks
  apply (dedupMasks_mem _ _).mpr
  exact List.mem_map.mpr ⟨_,cand,(mask_perm (cp.map (cellId n))).symm⟩

end RowParity


-- Verified shared module: Reflect
namespace RowParity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def FullPlacement.comp (p q : FullPlacement) : FullPlacement :=
  ⟨xor p.swap q.swap,
    ⟨xor p.axis.flipX (if p.swap then q.axis.flipY else q.axis.flipX),
     xor p.axis.flipY (if p.swap then q.axis.flipX else q.axis.flipY),
     (if p.axis.flipX then -(if p.swap then q.axis.ty else q.axis.tx) else (if p.swap then q.axis.ty else q.axis.tx)) + p.axis.tx,
     (if p.axis.flipY then -(if p.swap then q.axis.tx else q.axis.ty) else (if p.swap then q.axis.tx else q.axis.ty)) + p.axis.ty⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem FullPlacement.comp_act (p q : FullPlacement) (a : ICell) :
    (p.comp q).act a = p.act (q.act a) := by
  rcases p with ⟨ps,⟨px,py,ptx,pty⟩⟩
  rcases q with ⟨qs,⟨qx,qy,qtx,qty⟩⟩
  cases ps <;> cases px <;> cases py <;> cases qs <;> cases qx <;> cases qy <;>
    simp [FullPlacement.comp,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,xor] <;> constructor <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem transport_copies (s r : List ICell) (q : FullPlacement)
    (eq : s.Perm (r.map q.act))
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    ∀ t∈tiles, ((cells t).map asInt).Perm (r.map ((place t).comp q).act) := by
  intro t ht
  have pe := (copies t ht).trans (eq.map (place t).act)
  rw [List.map_map] at pe
  have he : (place t).act ∘ q.act = ((place t).comp q).act := by funext a; exact (FullPlacement.comp_act _ _ _).symm
  rw [he] at pe
  exact pe
end RowParity


-- Verified shared module: MaskOrbit
namespace RowParity
open FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure MaskRep where
  shape : List ICell
  tree : RejectTree Nat

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def verifyRep (n : Nat) (r : MaskRep) : Bool :=
  r.shape.any (fun c=>decide (c.1=0)) &&
  r.shape.any (fun c=>decide (c.2=0)) &&
  r.shape.all (fun c=>decide (0 ≤ c.1 ∧ 0 ≤ c.2)) &&
  checkMask (candidateMasks n r.shape) n (maskOf (boardIds n)) r.tree

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verifyRep_reject (n : Nat) (r : MaskRep) (h : verifyRep n r=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (r.shape.map (place t).act)) : False := by
  unfold verifyRep at h
  have h1:=Bool.and_eq_true_iff.mp h
  have h2:=Bool.and_eq_true_iff.mp h1.1
  have h3:=Bool.and_eq_true_iff.mp h2.1
  obtain ⟨a,ha,hax⟩:=List.any_eq_true.mp h3.1
  obtain ⟨b,hb,hby⟩:=List.any_eq_true.mp h3.2
  exact maskTree_reject_tiling n r.shape r.tree ⟨a,ha,of_decide_eq_true hax⟩
    ⟨b,hb,of_decide_eq_true hby⟩ (fun c hc=>of_decide_eq_true (List.all_eq_true.mp h2.2 c hc))
    h1.2 tiles cells place partition copies

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure OrbitWitness where
  rid : Nat
  transform : FullPlacement

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def witnessCheck (rs : List MaskRep) (s : List ICell) (w : OrbitWitness) : Bool :=
  match rs[w.rid]? with
  | none => false
  | some r => decide (s.Perm (r.shape.map w.transform.act))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def orbitCheck (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness) : Bool :=
  decide (ss.length=ws.length) && (ss.zip ws).all (fun (s,w)=>witnessCheck rs s w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbit_reject (n : Nat) (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (checked : rs.all (verifyRep n)=true) (covered : orbitCheck ss rs ws=true)
    (s : List ICell) (hs : s∈ss)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  have co := Bool.and_eq_true_iff.mp covered
  obtain ⟨w,hw⟩ := zip_cover_left ss ws (of_decide_eq_true co.1) s hs
  have chk := List.all_eq_true.mp co.2 (s,w) hw
  change witnessCheck rs s w=true at chk
  unfold witnessCheck at chk
  split at chk
  · contradiction
  · rename_i r hr
    have hrm : r∈rs := List.mem_of_getElem? hr
    exact verifyRep_reject n r (List.all_eq_true.mp checked r hrm) tiles cells
      (fun t=>(place t).comp w.transform) partition
      (transport_copies s r.shape w.transform (of_decide_eq_true chk) tiles cells place copies)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_width_two_orbit (n : Nat) (hn : 3 ≤ n)
    (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (enumerated : shapesDP n=ss) (checked : rs.all (verifyRep n)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1 < (n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesAdj_complete n z nd sz co bd cols zy
  have hs' : s∈ss := by
    rw [←enumerated,shapesDP_eq n (by omega)]
    exact hs
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact orbit_reject n ss rs ws checked covered s hs' tiles cells
     (fun t=>(place t).shiftSourceY k) partition actual

end RowParity


-- Verified shared module: ShiftMask
namespace FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_shift_map (s : List Nat) (d : Nat) :
    maskOf (s.map (fun a=>a+d)) = maskOf s <<< d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft]
  by_cases hi : d ≤ i
  · rw [show decide (i ≥ d)=true from decide_eq_true hi, Bool.true_and]
    cases h1 : (maskOf (s.map (fun a=>a+d))).testBit i <;>
      cases h2 : (maskOf s).testBit (i-d) <;> try rfl
    · have hs := (mask_bit s (i-d)).mp h2
      have hm : i∈s.map (fun a=>a+d) := List.mem_map.mpr ⟨i-d,hs,by omega⟩
      rw [(mask_bit _ _).mpr hm] at h1
      contradiction
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp ((mask_bit _ _).mp h1)
      have hh : i-d=a := by omega
      rw [(mask_bit _ _).mpr (hh ▸ ha)] at h2
      contradiction
  · rw [show decide (i ≥ d)=false from decide_eq_false hi, Bool.false_and]
    cases h1 : (maskOf (s.map (fun a=>a+d))).testBit i
    · rfl
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp ((mask_bit _ _).mp h1)
      omega
end FiniteCover
namespace RowParity
open FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def basePlacement (s : List ICell) (sw fx fy : Bool) : FullPlacement :=
  ⟨sw,⟨fx,fy,
    if fx then (if sw then maxCoord Prod.snd s else maxCoord Prod.fst s : Nat) else 0,
    if fy then (if sw then maxCoord Prod.fst s else maxCoord Prod.snd s : Nat) else 0⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_nonneg (s : List ICell) (sw fx fy : Bool) (a : ICell) (ha : a∈s)
    (nn : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2) :
    0 ≤ ((basePlacement s sw fx fy).act a).1 ∧ 0 ≤ ((basePlacement s sw fx fy).act a).2 := by
  have h1:=maxCoord_bound Prod.fst s a ha
  have h2:=maxCoord_bound Prod.snd s a ha
  have hh:=nn a ha
  cases sw <;> cases fx <;> cases fy <;>
    simp [basePlacement,FullPlacement.act,AxisPlacement.act,AxisPlacement.row] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shiftMasks (n : Nat) (s : List ICell) : List Nat :=
  dedupMasks ([false,true].flatMap fun sw =>
    [false,true].flatMap fun fx =>
      [false,true].flatMap fun fy =>
        let base := maskOf (s.map (fun a=>cellId n ((basePlacement s sw fx fy).act a)))
        let w := if sw then maxCoord Prod.snd s else maxCoord Prod.fst s
        let h := if sw then maxCoord Prod.fst s else maxCoord Prod.snd s
        (List.range (n-w)).flatMap fun x=>
          (List.range (n-h)).map fun y=>base <<< (n*x+y))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shifted_cellId (n : Nat) (s : List ICell) (sw fx fy : Bool) (a : ICell) (ha : a∈s)
    (nn : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2) (x y : Nat) :
    let p := basePlacement s sw fx fy
    let q : FullPlacement := ⟨sw,⟨fx,fy,p.axis.tx+x,p.axis.ty+y⟩⟩
    cellId n (q.act a) = cellId n (p.act a) + (n*x+y) := by
  let p := basePlacement s sw fx fy
  have h := base_nonneg s sw fx fy a ha nn
  change cellId n ((⟨sw,⟨fx,fy,p.axis.tx+x,p.axis.ty+y⟩⟩ : FullPlacement).act a) =
    cellId n (p.act a)+(n*x+y)
  have qeq : (⟨sw,⟨fx,fy,p.axis.tx+x,p.axis.ty+y⟩⟩ : FullPlacement).act a =
      ((p.act a).1+x,(p.act a).2+y) := by
    cases sw <;> cases fx <;> cases fy <;>
      simp [p,basePlacement,FullPlacement.act,AxisPlacement.act,AxisPlacement.row] <;> (try constructor) <;> omega
  rw [qeq]
  have hx : 0 ≤ (p.act a).1 := h.1
  have hy : 0 ≤ (p.act a).2 := h.2
  simp [cellId,Int.toNat_add hx (by omega : 0 ≤ (x:Int)),Int.toNat_add hy (by omega : 0 ≤ (y:Int)),Nat.mul_add]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem candidate_shift_mem (n : Nat) (s : List ICell) (p : FullPlacement)
    (nn : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2)
    (hp : p∈boxPlacements n (maxCoord Prod.fst s) (maxCoord Prod.snd s)) :
    maskOf ((s.map p.act).map (cellId n))∈shiftMasks n s := by
  unfold boxPlacements at hp
  obtain ⟨sw,hsw,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨fx,hfx,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨fy,hfy,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨tx,htx,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨ty,hty,rfl⟩:=List.mem_map.mp hp
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp htx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hty
  have he : ((s.map (FullPlacement.act ⟨sw,⟨fx,fy,
      ((if fx then x+(if sw then maxCoord Prod.snd s else maxCoord Prod.fst s) else x):Nat),
      ((if fy then y+(if sw then maxCoord Prod.fst s else maxCoord Prod.snd s) else y):Nat)⟩⟩)).map (cellId n)) =
      (s.map (fun a=>cellId n ((basePlacement s sw fx fy).act a))).map (fun a=>a+(n*x+y)) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro a ha
    have h := shifted_cellId n s sw fx fy a ha nn x y
    cases sw <;> cases fx <;> cases fy <;>
      simp [basePlacement,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,Function.comp_def,Nat.add_comm,Int.add_comm] at h ⊢ <;> exact h
  rw [he,mask_shift_map]
  unfold shiftMasks
  apply (dedupMasks_mem _ _).mpr
  apply List.mem_flatMap.mpr
  refine ⟨sw,hsw,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fx,hfx,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fy,hfy,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,?_⟩
  exact List.mem_map.mpr ⟨y,hy,rfl⟩
end RowParity


-- Verified shared module: ShiftBridge
namespace RowParity
open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shiftTree_reject_tiling (n : Nat) (s : List ICell) (tree : RejectTree Nat)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nn : ∀ a∈s,0 ≤ a.1 ∧ 0 ≤ a.2)
    (checked : checkMask (shiftMasks n s) n (maskOf (boardIds n)) tree=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap,Function.comp_def] using partition.map asInt
  let ids := ts.map (fun l=>l.map (cellId n))
  have ci : ids.flatten.Perm (boardIds n) := by
    simpa [ids,boardIds,List.map_flatMap,List.flatMap] using cov.map (cellId n)
  refine checkMask_reject _ _ _ _ ids (id_nodup n _ (iboard_nodup n) (fun _ h=>h)) ci ?_ checked
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  have cp := copies t ht
  have cand : s.map (place t).act∈candidatesBox n s :=
    candidateBox_mem n s (place t) zeroX zeroY nn (fun a ha=>cov.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩))
  obtain ⟨q,hq,he⟩ := List.mem_map.mp cand
  have hshift := candidate_shift_mem n s q nn hq
  rw [he] at hshift
  rw [mask_perm (cp.map (cellId n))]
  exact hshift

end RowParity


-- Verified shared module: ShiftOrbit
namespace RowParity
open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def verifyShiftRep (n : Nat) (r : MaskRep) : Bool :=
  r.shape.any (fun c=>decide (c.1=0)) &&
  r.shape.any (fun c=>decide (c.2=0)) &&
  r.shape.all (fun c=>decide (0 ≤ c.1 ∧ 0 ≤ c.2)) &&
  checkMask (shiftMasks n r.shape) n (maskOf (boardIds n)) r.tree

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verifyShiftRep_reject (n : Nat) (r : MaskRep) (h : verifyShiftRep n r=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (r.shape.map (place t).act)) : False := by
  unfold verifyShiftRep at h
  have h1:=Bool.and_eq_true_iff.mp h
  have h2:=Bool.and_eq_true_iff.mp h1.1
  have h3:=Bool.and_eq_true_iff.mp h2.1
  obtain ⟨a,ha,hax⟩:=List.any_eq_true.mp h3.1
  obtain ⟨b,hb,hby⟩:=List.any_eq_true.mp h3.2
  exact shiftTree_reject_tiling n r.shape r.tree ⟨a,ha,of_decide_eq_true hax⟩
    ⟨b,hb,of_decide_eq_true hby⟩ (fun c hc=>of_decide_eq_true (List.all_eq_true.mp h2.2 c hc))
    h1.2 tiles cells place partition copies

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shift_orbit_reject (n : Nat) (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (checked : rs.all (verifyShiftRep n)=true) (covered : orbitCheck ss rs ws=true)
    (s : List ICell) (hs : s∈ss)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  have co := Bool.and_eq_true_iff.mp covered
  obtain ⟨w,hw⟩ := zip_cover_left ss ws (of_decide_eq_true co.1) s hs
  have chk := List.all_eq_true.mp co.2 (s,w) hw
  change witnessCheck rs s w=true at chk
  unfold witnessCheck at chk
  split at chk
  · contradiction
  · rename_i r hr
    have hrm : r∈rs := List.mem_of_getElem? hr
    exact verifyShiftRep_reject n r (List.all_eq_true.mp checked r hrm) tiles cells
      (fun t=>(place t).comp w.transform) partition
      (transport_copies s r.shape w.transform (of_decide_eq_true chk) tiles cells place copies)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_width_two_shift_orbit (n : Nat) (hn : 3 ≤ n)
    (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (enumerated : shapesDP n=ss) (checked : rs.all (verifyShiftRep n)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0 ≤ c.1 ∧ c.1 < (n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesAdj_complete n z nd sz co bd cols zy
  have hs' : s∈ss := by
    rw [←enumerated,shapesDP_eq n (by omega)]
    exact hs
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact shift_orbit_reject n ss rs ws checked covered s hs' tiles cells
     (fun t=>(place t).shiftSourceY k) partition actual

end RowParity


-- Verified shared module: ColumnGap
namespace RowParity


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_column_gap (s : List ICell) (n : Nat) (size : s.length=n)
    (hn : 3 ≤ n) (conn : IConnected s)
    (columns : ∀ j < n-2, ∃ c∈s,c.1=(j:Int))
    (x : Int) (ha : (x,0)∈s) (hb : (x,2)∈s) :
    (x,1)∈s := by
  by_cases hm : (x,1)∈s
  · exact hm
  · let tops := s.filter (fun c => !(hasAbove s c))
    let rest := tops.filter (fun c => decide (c≠(x,0)))
    let others := s.filter (hasAbove s)
    have haTop : (x,0)∈tops := List.mem_filter.mpr ⟨ha,by simp [hasAbove,hm]⟩
    have hrest : n-2 ≤ rest.length := by
      let tx := rest.map fun c => c.1.toNat
      have hcov : ∀ j∈List.range (n-2), j∈tx := by
        intro j hj
        obtain ⟨c,hc,hcx,hmax⟩ := column_max s (j:Int) (columns j (List.mem_range.mp hj))
        have hn' : (c.1,c.2+1)∉s := by
          intro h
          have he:=hmax (c.1,c.2+1) h hcx
          simp only at he
          omega
        have htop : c∈tops := List.mem_filter.mpr ⟨hc,by simp [hasAbove,hn']⟩
        have hne : c≠(x,0) := by
          intro he
          subst c
          have hh := hmax (x,2) hb (by simpa using hcx)
          simp at hh
        exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨htop,by simp [hne]⟩,by omega⟩
      have hh := AxisForce.cover_length (List.range (n-2)) tx List.nodup_range hcov
      simpa [tx] using hh
    have hsum := complementary_filter_lengths tops (fun c=>decide (c≠(x,0)))
    change rest.length + (tops.filter (fun c=> !(decide (c≠(x,0))))).length = tops.length at hsum
    have hex : (x,0)∈tops.filter (fun c=> !(decide (c≠(x,0)))) :=
      List.mem_filter.mpr ⟨haTop,by simp⟩
    have hp := List.length_pos_of_mem hex
    have htop : n-2+1 ≤ tops.length := by omega
    have hsum' := complementary_filter_lengths s (hasAbove s)
    change others.length+tops.length=s.length at hsum'
    rw [size] at hsum'
    obtain ⟨u,hu,v,hv,huy,hvy,hx⟩ :=
      iwalk_vertical_cross s (x,0) (x,2) (conn _ ha _ hb) 0 (by omega) (by omega)
    obtain ⟨p,hp',q,hq,hpy,hqy,hpx⟩ :=
      iwalk_vertical_cross s (x,0) (x,2) (conn _ ha _ hb) 1 (by omega) (by omega)
    have huv : (u.1,u.2+1)=v := by apply Prod.ext <;> omega
    have hpq : (p.1,p.2+1)=q := by apply Prod.ext <;> omega
    have hu' : u∈others := List.mem_filter.mpr ⟨hu,by simp [hasAbove,huv,hv]⟩
    have hp'' : p∈others := List.mem_filter.mpr ⟨hp',by simp [hasAbove,hpq,hq]⟩
    have htwo : 2 ≤ others.length := by
      let oy := others.map (fun c=>c.2.toNat)
      have hcov : ∀ a∈[0,1],a∈oy := by
        intro a hh
        simp at hh
        rcases hh with rfl|rfl
        · exact List.mem_map.mpr ⟨u,hu',by omega⟩
        · exact List.mem_map.mpr ⟨p,hp'',by omega⟩
      have hh := AxisForce.cover_length [0,1] oy (by decide) hcov
      simpa [oy] using hh
    omega
end RowParity

namespace RowParity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def gapFree (s : List ICell) : Bool :=
  s.all (fun c=> !(decide (c.2=0) && decide ((c.1,2)∈s)) || decide ((c.1,1)∈s))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gapFree_complete (s : List ICell) (n : Nat) (size : s.length=n)
    (hn : 3 ≤ n) (conn : IConnected s) (cols : ∀ j < n-2, ∃ c∈s,c.1=(j:Int)) :
    gapFree s=true := by
  apply List.all_eq_true.mpr
  intro c hc
  by_cases hy : c.2=0
  · by_cases hb : (c.1,2)∈s
    · have ha : (c.1,0)∈s := by simpa [←hy] using hc
      have hm := no_column_gap s n size hn conn cols c.1 ha hb
      simp [hy,hb,hm]
    · simp [hy,hb]
  · simp [hy]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapesGap (n : Nat) : List (List ICell) :=
  (shapeDP (n-2)).2.2.filter (fun s=>s.any (fun c=>decide (c.2=0)) && gapFree s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapesGap_complete (n : Nat) (hn : 3 ≤ n) (s : List ICell) (nd : s.Nodup)
    (size : s.length=n) (conn : IConnected s)
    (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < ((n-2:Nat):Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < n-2, ∃ c∈s,c.1=(j:Int)) (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapesGap n,s.Perm z := by
  have joins : ∀ j : Nat,j+1 < n-2 → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s := by
    intro j hj
    obtain ⟨a,ha,hax⟩ := cols j (by omega)
    obtain ⟨b,hb,hbx⟩ := cols (j+1) hj
    obtain ⟨y,h1,h2⟩ := iwalk_horiz_cross s a b (conn a ha b hb) j (by omega) (by omega)
    exact ⟨y,h1,by simpa using h2⟩
  obtain ⟨z,hz,p⟩ := shapeOptionsAdj_complete (n-2) n s nd size bounds cols joins
  have hdp : z∈(shapeDP (n-2)).2.2 := by
    rw [(dp_correct (n-2)).2.2,show n-2+2=n by omega]
    exact hz
  obtain ⟨c,hc,cy⟩ := zeroY
  have hzero : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  have zcols : ∀ j < n-2, ∃ c∈z,c.1=(j:Int) := by
    intro j hj
    obtain ⟨c,hc,hx⟩ := cols j hj
    exact ⟨c,p.mem_iff.mp hc,hx⟩
  refine ⟨z,List.mem_filter.mpr ⟨hdp,?_⟩,p⟩
  rw [hzero,gapFree_complete z n (p.length_eq.symm.trans size) hn (iconn_perm p conn) zcols]
  rfl

open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_width_two_gap_orbit (n : Nat) (hn : 3 ≤ n)
    (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (enumerated : shapesGap n=ss) (checked : rs.all (verifyShiftRep n)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat)) (bound : ∀ c∈proto,0 ≤ c.1 ∧ c.1 < (n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesGap_complete n hn z nd sz co bd cols zy
  have hs' : s∈ss := by rw [←enumerated]; exact hs
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact shift_orbit_reject n ss rs ws checked covered s hs' tiles cells
    (fun t=>(place t).shiftSourceY k) partition actual
end RowParity


-- Verified shared module: GoodColsBase
namespace RowParity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def colChoicesGood (x : Nat) : List (List ICell) :=
  (colChoices x).filter gapFree

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gapFree_of_noholes (s : List ICell)
    (h : ∀ x : Int,(x,0)∈s → (x,2)∈s → (x,1)∈s) : gapFree s=true := by
  apply List.all_eq_true.mpr
  intro c hc
  by_cases hy : c.2=0
  · by_cases hb : (c.1,2)∈s
    · have ha : (c.1,0)∈s := by simpa [←hy] using hc
      have hm := h c.1 ha hb
      simp [hy,hb,hm]
    · simp [hy,hb]
  · simp [hy]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeOptionsGood : Nat → Nat → List (List ICell)
  | 0, k => if k=0 then [[]] else []
  | w+1,k => (colChoicesGood w).flatMap fun col =>
      if col.length+w ≤ k then ((shapeOptionsGood w (k-col.length)).filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map (fun s => col++s) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapeOptionsGood_complete (w k : Nat) (s : List ICell) (nd : s.Nodup)
    (size : s.length=k) (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < (w:Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < w, ∃ c∈s, c.1=(j:Int))
    (joins : ∀ j : Nat, j+1 < w → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s)
    (holes : ∀ x : Int,(x,0)∈s → (x,2)∈s → (x,1)∈s) :
    ∃ z∈shapeOptionsGood w k, s.Perm z := by
  induction w generalizing s k with
  | zero =>
    have hs : s=[] := by
      cases s with
      | nil => rfl
      | cons a l =>
        have ha:=bounds a (by simp)
        omega
    subst s
    simp at size
    subst k
    exact ⟨[],by simp [shapeOptionsGood],List.Perm.refl _⟩
  | succ w ih =>
    let c := s.filter (fun a => decide (a.1=(w:Int)))
    let r := s.filter (fun a => !(decide (a.1=(w:Int))))
    have p : (c++r).Perm s := List.filter_append_perm _ _
    have hc : ∀ a∈c,a.1=w ∧ 0 ≤ a.2 ∧ a.2 ≤ 2 := by
      intro a ha
      have h := List.mem_filter.mp ha
      exact ⟨of_decide_eq_true h.2,(bounds a h.1).2.2⟩
    have hn : c≠[] := by
      obtain ⟨a,ha,hax⟩ := cols w (by omega)
      have hm : a∈c := List.mem_filter.mpr ⟨ha,by simp [hax]⟩
      intro h; rw [h] at hm; simp at hm
    obtain ⟨z,hz,hp⟩ := colChoice_complete w c (nd.sublist List.filter_sublist) hn hc
    have hzGood : z∈colChoicesGood w := by
      refine List.mem_filter.mpr ⟨hz,gapFree_of_noholes z ?_⟩
      intro x hx0 hx2
      have hc0 := hp.mem_iff.mpr hx0
      have hc2 := hp.mem_iff.mpr hx2
      have hxw : x=(w:Int) := (hc (x,0) hc0).1
      have h0 := (List.mem_filter.mp hc0).1
      have h2 := (List.mem_filter.mp hc2).1
      have h1 := holes x h0 h2
      exact hp.mem_iff.mp (List.mem_filter.mpr ⟨h1,by simp [hxw]⟩)
    have lens := p.length_eq
    simp only [List.length_append,size] at lens
    have lz:=hp.length_eq
    have hr : ∀ a∈r,0 ≤ a.1 ∧ a.1 < (w:Int) ∧ 0 ≤ a.2 ∧ a.2 ≤ 2 := by
      intro a ha
      have hh := List.mem_filter.mp ha
      have hb := bounds a hh.1
      simp at hh
      omega
    have rc : ∀ j < w, ∃ a∈r,a.1=(j:Int) := by
      intro j hj
      obtain ⟨a,ha,hax⟩ := cols j (by omega)
      exact ⟨a,List.mem_filter.mpr ⟨ha,by simp [hax];omega⟩,hax⟩
    have minr : w ≤ r.length := by
      let rx := r.map (fun a=>a.1.toNat)
      have hcov : ∀ j∈List.range w,j∈rx := by
        intro j hj
        obtain ⟨a,ha,hax⟩ := rc j (List.mem_range.mp hj)
        exact List.mem_map.mpr ⟨a,ha,by simp [hax]⟩
      have hh := AxisForce.cover_length (List.range w) rx List.nodup_range hcov
      simpa [rx] using hh
    have rjoin : ∀ j : Nat, j+1 < w → ∃ y : Int, ((j:Int),y)∈r ∧ (((j+1:Nat):Int),y)∈r := by
      intro j hj
      obtain ⟨y,h1,h2⟩ := joins j (by omega)
      refine ⟨y,List.mem_filter.mpr ⟨h1,?_⟩,List.mem_filter.mpr ⟨h2,?_⟩⟩ <;> simp <;> omega
    have rholes : ∀ x : Int,(x,0)∈r → (x,2)∈r → (x,1)∈r := by
      intro x h0 h2
      have ha := List.mem_filter.mp h0
      have hb := List.mem_filter.mp h2
      exact List.mem_filter.mpr ⟨holes x ha.1 hb.1,ha.2⟩
    obtain ⟨q,hq,hqr⟩ := ih (k-z.length) r (nd.sublist List.filter_sublist) (by omega) hr rc rjoin rholes
    refine ⟨z++q, ?_, p.symm.trans (hp.append hqr)⟩
    apply List.mem_flatMap.mpr
    refine ⟨z,hzGood,?_⟩
    simp only [show z.length+w ≤ k by omega,if_true]
    apply List.mem_map.mpr
    refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,rfl⟩
    by_cases hw : w=0
    · simp [hw]
    · obtain ⟨y,h1,h2⟩ := joins (w-1) (by omega)
      have h2' : ((w:Int),y)∈s := by
        have he : w-1+1=w := by omega
        rw [he] at h2
        exact h2
      have hz' : ((w:Int),y)∈z := hp.mem_iff.mp (List.mem_filter.mpr ⟨h2',by simp⟩)
      have hq' : (((w-1:Nat):Int),y)∈q := hqr.mem_iff.mp (List.mem_filter.mpr ⟨h1,by simp;omega⟩)
      have ex : z.any (fun a=>q.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2)))=true :=
        List.any_eq_true.mpr ⟨_,hz',List.any_eq_true.mpr ⟨_,hq',by simp⟩⟩
      rw [ex]
      simp



end RowParity


-- Verified shared module: GoodDP
namespace RowParity





set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dpStepGood (w e : Nat) (prev : ThreeShapes) : List (List ICell) :=
  (colChoicesGood w).flatMap fun col =>
    if col.length ≤ e+1 then
      let d := e+1-col.length
      appendColumn w (if d=0 then prev.1 else if d=1 then prev.2.1 else prev.2.2) col
    else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeDPGood : Nat → ThreeShapes
  | 0 => ([[]],[],[])
  | w+1 =>
    let p := shapeDPGood w
    (dpStepGood w 0 p,dpStepGood w 1 p,dpStepGood w 2 p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dp_correct_good (w : Nat) :
    (shapeDPGood w).1=shapeOptionsGood w w ∧
    (shapeDPGood w).2.1=shapeOptionsGood w (w+1) ∧
    (shapeDPGood w).2.2=shapeOptionsGood w (w+2) := by
  induction w with
  | zero => simp [shapeDPGood,shapeOptionsGood]
  | succ w ih =>
    rcases ih with ⟨h0,h1,h2⟩
    have step (e : Nat) (he : e ≤ 2) :
        dpStepGood w e (shapeDPGood w)=shapeOptionsGood (w+1) (w+1+e) := by
      simp only [dpStepGood,shapeOptionsGood]
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro col hc
      have hl:=colChoice_len w col (List.mem_filter.mp hc).1
      by_cases h : col.length ≤ e+1
      · simp only [h,if_true,show col.length+w ≤ w+1+e by omega]
        let d := e+1-col.length
        have hd : d ≤ 2 := by dsimp [d] <;> omega
        have hk : w+1+e-col.length=w+d := by dsimp [d] <;> omega
        rw [hk]
        change appendColumn w (if d=0 then (shapeDPGood w).1 else if d=1 then (shapeDPGood w).2.1 else (shapeDPGood w).2.2) col =
          appendColumn w (shapeOptionsGood w (w+d)) col
        have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases hd' with h|h|h <;> simp [h,h0,h1,h2]
      · simp [h,show ¬col.length+w ≤ w+1+e by omega]
    exact ⟨step 0 (by decide),step 1 (by decide),step 2 (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapesGoodDP (n : Nat) : List (List ICell) :=
  (shapeDPGood (n-2)).2.2 |>.filter (fun s=>s.any (fun c=>decide (c.2=0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapesGoodDP_complete (n : Nat) (hn : 3 ≤ n) (s : List ICell) (nd : s.Nodup)
    (size : s.length=n) (conn : IConnected s)
    (bounds : ∀ c∈s,0 ≤ c.1 ∧ c.1 < ((n-2:Nat):Int) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2)
    (cols : ∀ j < n-2, ∃ c∈s,c.1=(j:Int)) (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapesGoodDP n,s.Perm z := by
  have joins : ∀ j : Nat,j+1 < n-2 → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s := by
    intro j hj
    obtain ⟨a,ha,hax⟩ := cols j (by omega)
    obtain ⟨b,hb,hbx⟩ := cols (j+1) hj
    obtain ⟨y,h1,h2⟩ := iwalk_horiz_cross s a b (conn a ha b hb) j (by omega) (by omega)
    exact ⟨y,h1,by simpa using h2⟩
  obtain ⟨z,hz,p⟩ := shapeOptionsGood_complete (n-2) n s nd size bounds cols joins
    (fun x ha hb => no_column_gap s n size hn conn cols x ha hb)
  have hdp : z∈(shapeDPGood (n-2)).2.2 := by
    rw [(dp_correct_good (n-2)).2.2,show n-2+2=n by omega]
    exact hz
  obtain ⟨c,hc,cy⟩ := zeroY
  exact ⟨z,List.mem_filter.mpr ⟨hdp,List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩⟩,p⟩

open FiniteCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_width_two_good_orbit (n : Nat) (hn : 3 ≤ n)
    (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (enumerated : shapesGoodDP n=ss) (checked : rs.all (verifyShiftRep n)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat)) (bound : ∀ c∈proto,0 ≤ c.1 ∧ c.1 < (n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesGoodDP_complete n hn z nd sz co bd cols zy
  have hs' : s∈ss := by rw [←enumerated]; exact hs
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact shift_orbit_reject n ss rs ws checked covered s hs' tiles cells
    (fun t=>(place t).shiftSourceY k) partition actual
end RowParity


-- Verified shared module: OrbitAppend
namespace RowParity
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbitCheck_append (ss tt : List (List ICell)) (rs : List MaskRep) (ws vs : List OrbitWitness)
    (a : orbitCheck ss rs ws=true) (b : orbitCheck tt rs vs=true) :
    orbitCheck (ss++tt) rs (ws++vs)=true := by
  have ha := Bool.and_eq_true_iff.mp a
  have hb := Bool.and_eq_true_iff.mp b
  have la : ss.length=ws.length := of_decide_eq_true ha.1
  have lb : tt.length=vs.length := of_decide_eq_true hb.1
  unfold orbitCheck
  rw [List.zip_append la,List.all_append,ha.2,hb.2]
  simp [la,lb]
end RowParity


-- Verified shared module: TripleGeometry
namespace TripleGeometry
open RowParity FiniteCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tripleShape (s : List ICell) : Bool :=
  (List.range 11).any (fun x => decide (((x : Int),0) ∈ s) &&
    decide (((x : Int),1) ∈ s) && decide (((x : Int),2) ∈ s))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tripleWitness (s : List ICell) : Prop :=
  ∃ c ∈ s, ∃ e ∈ s, ∃ f ∈ s,
    c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ c.1 = e.1 ∧ c.1 = f.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tripleShape_of_witness (s : List ICell)
    (bd : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 < 11 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2)
    (hw : tripleWitness s) : tripleShape s = true := by
  obtain ⟨c,hc,e,he,f,hf,hce,hcf,hef,hxe,hxf⟩ := hw
  have hyce : c.2 ≠ e.2 := fun h => hce (Prod.ext hxe h)
  have hycf : c.2 ≠ f.2 := fun h => hcf (Prod.ext hxf h)
  have hyef : e.2 ≠ f.2 := fun h => hef (Prod.ext (hxe.symm.trans hxf) h)
  have bc := bd c hc
  have be := bd e he
  have bf := bd f hf
  have rows (r : Int) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) : (c.1,r) ∈ s := by
    by_cases h : c.2 = r
    · exact (show c = (c.1,r) from Prod.ext rfl h) ▸ hc
    by_cases h' : e.2 = r
    · exact (show e = (c.1,r) from Prod.ext hxe.symm h') ▸ he
    by_cases h'' : f.2 = r
    · exact (show f = (c.1,r) from Prod.ext hxf.symm h'') ▸ hf
    omega
  have hx : (c.1.toNat : Int) = c.1 := Int.toNat_of_nonneg bc.1
  unfold tripleShape
  refine List.any_eq_true.mpr ⟨c.1.toNat, List.mem_range.mpr (by omega), ?_⟩
  simp only [hx,decide_eq_true (rows 0 (by omega) (by omega)),decide_eq_true (rows 1 (by omega) (by omega)),decide_eq_true (rows 2 (by omega) (by omega)),Bool.and_self]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_triple_width11 (ss : List (List ICell)) (rs : List MaskRep)
    (ws : List OrbitWitness)
    (enumerated : (shapesGoodDP 13).filter tripleShape=ss)
    (checked : rs.all (verifyShiftRep 13)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=13) (nd : proto.Nodup)
    (conn : IConnected proto) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=10) (bound : ∀ c∈proto,0 ≤ c.1 ∧ c.1 < 11)
    (htriple : tripleWitness proto)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square 13))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two 13 (by decide) proto size nd conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesGoodDP_complete 13 (by decide) z nd sz co bd cols zy
  have memT (c : ICell) (hc : c∈proto) : translateDown k c ∈ s :=
    p.mem_iff.mp (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have htw : tripleWitness s := by
    obtain ⟨c,hc,e,he,f,hf,hce,hcf,hef,hxe,hxf⟩ := htriple
    exact ⟨translateDown k c,memT c hc,translateDown k e,memT e he,
      translateDown k f,memT f hf,(fun h=>hce (translateDown_inj k h)),
      (fun h=>hcf (translateDown_inj k h)),(fun h=>hef (translateDown_inj k h)),hxe,hxf⟩
  have hbds : ∀ c ∈ s, 0 ≤ c.1 ∧ c.1 < 11 ∧ 0 ≤ c.2 ∧ c.2 ≤ 2 := by
    intro c hc
    exact bd c (p.mem_iff.mpr hc)
  have hs' : s∈ss := by
    rw [←enumerated]
    exact List.mem_filter.mpr ⟨hs,tripleShape_of_witness s hbds htw⟩
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact shift_orbit_reject 13 ss rs ws checked covered s hs' tiles cells
    (fun t=>(place t).shiftSourceY k) partition actual

end TripleGeometry


-- Verified shared module: CenterHighGeometry
namespace CenterHighGeometry
open RowParity FiniteCover TripleGeometry

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerHighShape (s : List ICell) : Bool :=
  s.any (fun c => decide (c.2=2)) && !tripleShape s &&
    decide (10 < s.countP (fun c=>decide (c.2=1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerBound (s : List ICell) (m : Nat) : Prop :=
  ∃ y : Int, (∃ z∈s,z.2=y-1) ∧ (∃ z∈s,z.2=y+1) ∧
    s.countP (fun c=>decide (c.2=y)) ≤ m

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_centerhigh_width11 (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (enumerated : (shapesGoodDP 13).filter centerHighShape=ss)
    (checked : rs.all (verifyShiftRep 13)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=13) (nd : proto.Nodup)
    (conn : IConnected proto) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=10) (bound : ∀ c∈proto,0 ≤ c.1 ∧ c.1 < 11)
    (nflat : ¬ ∀ c∈proto, ∀ e∈proto, c.2-e.2 ≤ 1)
    (ntriple : ¬ tripleWitness proto)
    (h8 : ¬ centerBound proto 10)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square 13))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two 13 (by decide) proto size nd conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesGoodDP_complete 13 (by decide) z nd sz co bd cols zy
  have memT (c : ICell) (hc : c∈proto) : translateDown k c ∈ s :=
    p.mem_iff.mp (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have bdS (c : ICell) (hc : c∈s) := bd c (p.mem_iff.mpr hc)
  have sTop : ∃ c∈s,c.2=2 := by
    apply Classical.byContradiction; intro hn
    apply nflat
    intro c hc e he
    have bc := bdS _ (memT c hc)
    have be := bdS _ (memT e he)
    have nc : (translateDown k c).2≠2 := fun h=>hn ⟨_,memT c hc,h⟩
    change 0 ≤ c.1 ∧ c.1 < (13-2:Nat) ∧ 0 ≤ c.2-k ∧ c.2-k ≤ 2 at bc
    change 0 ≤ e.1 ∧ e.1 < (13-2:Nat) ∧ 0 ≤ e.2-k ∧ e.2-k ≤ 2 at be
    change c.2-k≠2 at nc
    omega
  have notTr : tripleShape s=false := by
    by_cases ht : tripleShape s=true
    · exfalso
      apply ntriple
      unfold tripleShape at ht
      obtain ⟨x,_,hx⟩ := List.any_eq_true.mp ht
      have hs01 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).1
      have h0 := p.mem_iff.mpr (of_decide_eq_true hs01.1)
      have h1 := p.mem_iff.mpr (of_decide_eq_true hs01.2)
      have h2 := p.mem_iff.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2)
      obtain ⟨c,hc,ec⟩ := List.mem_map.mp h0
      obtain ⟨e,he,ee⟩ := List.mem_map.mp h1
      obtain ⟨f,hf,ef⟩ := List.mem_map.mp h2
      have hcx := congrArg Prod.fst ec
      have hex := congrArg Prod.fst ee
      have hfx := congrArg Prod.fst ef
      have hcy := congrArg Prod.snd ec
      have hey := congrArg Prod.snd ee
      have hfy := congrArg Prod.snd ef
      change c.1=(x:Int) at hcx
      change e.1=(x:Int) at hex
      change f.1=(x:Int) at hfx
      change c.2-k=0 at hcy
      change e.2-k=1 at hey
      change f.2-k=2 at hfy
      exact ⟨c,hc,e,he,f,hf,by intro h; rw [h] at hcy <;> omega,by intro h; rw [h] at hcy <;> omega,
        by intro h; rw [h] at hey <;> omega,hcx.trans hex.symm,hcx.trans hfx.symm⟩
    · cases h : tripleShape s <;> simp_all
  have hcount (y : Int) : s.countP (fun c=>decide (c.2=y)) =
      proto.countP (fun c=>decide (c.2=y+k)) := by
    rw [← p.countP_eq (fun c=>decide (c.2=y))]
    change (proto.map (translateDown k)).countP _ = _
    rw [List.countP_map]
    have he : (fun c : ICell => decide ((translateDown k c).2=y)) =
        (fun c : ICell => decide (c.2=y+k)) := by
      funext c
      by_cases h : c.2=y+k
      · have he : c.2-k=y := by omega
        simp [translateDown,h,he]
      · have he : c.2-k≠y := by omega
        simp [translateDown,h,he]
    simpa [Function.comp_def,he]
  have bound8 : 10 < s.countP (fun c=>decide (c.2=1)) := by
    apply Classical.byContradiction; intro hn
    apply h8
    obtain ⟨q,hq,hq0⟩ := zy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨t,ht,ht2⟩ := sTop
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr ht)
    change b.2-k=0 at hq0
    change c.2-k=2 at ht2
    exact ⟨1+k,⟨b,hb,by omega⟩,⟨c,hc,by omega⟩,by rw [←hcount 1] <;> omega⟩
  have hsel : centerHighShape s=true := by
    unfold centerHighShape
    rw [List.any_eq_true.mpr (by obtain ⟨c,hc,h⟩:=sTop; exact ⟨c,hc,decide_eq_true h⟩),notTr,
      decide_eq_true bound8]
    rfl
  have hs' : s∈ss := by
    rw [←enumerated]
    exact List.mem_filter.mpr ⟨hs,hsel⟩
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact shift_orbit_reject 13 ss rs ws checked covered s hs' tiles cells
    (fun t=>(place t).shiftSourceY k) partition actual
end CenterHighGeometry

-- Verified shared module: Prime13CenterHighTransport
namespace Prime13CenterHighTransport
open OMA.S_mo_487157
open Classical

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nodupMapping {α β : Type} (f : α → β) (s : List α)
    (nd : s.Nodup) (hi : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) :
    (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at nd
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      have hba := hi b (by simp [hb]) a (by simp) he
      exact nd.1 (hba ▸ hb)
    · exact ih nd.2 (by
        intro b hb c hc he
        exact hi b (by simp [hb]) c (by simp [hc]) he)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nodupFlat {α β : Type} (f : α → List β) (s : List α)
    (nd : s.Nodup) (hs : ∀ i ∈ s, (f i).Nodup)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    (s.flatMap f).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at nd
    refine ⟨hs a (by simp), ih nd.2 (by
      intro j hj; exact hs j (by simp [hj])) (by
        intro i hi j hj hn; exact sep i (by simp [hi]) j (by simp [hj]) hn), ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨j,hj,hxj⟩ := List.mem_flatMap.mp hy
    exact sep a (by simp) j (by simp [hj]) (by
      intro he; exact nd.1 (he ▸ hj)) x hx hxj

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem boardMem (p : Nat) (c : RowParity.Cell) :
    c ∈ RowParity.square p ↔ c.1 < p ∧ c.2 < p := by
  rcases c with ⟨x,y⟩
  simp [RowParity.square, List.mem_flatMap]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem boardNodup (p : Nat) : (RowParity.square p).Nodup := by
  unfold RowParity.square
  apply nodupFlat _ _ List.nodup_range
  · intro x _
    exact nodupMapping _ _ List.nodup_range (by
      intro a _ b _ he; exact congrArg Prod.snd he)
  · intro x _ y _ ne c hc hyc
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨w,_,he⟩ := List.mem_map.mp hyc
    exact ne (congrArg Prod.fst he).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sameMemPerm {α : Type} [DecidableEq α] (s t : List α)
    (ns : s.Nodup) (nt : t.Nodup) (h : ∀ a, a∈s ↔ a∈t) : s.Perm t := by
  exact (List.perm_ext_iff_of_nodup ns nt).mpr h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def orient (b : Bool) (z : Cell) : Cell := if b then (z.2,z.1) else z
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem orient_involution (b : Bool) (x : Cell) : orient b (orient b x) = x := by
  cases b <;> cases x <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem orient_inj (b : Bool) : Function.Injective (orient b) := by
  intro x y he
  simpa only [orient_involution] using congrArg (orient b) he
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def normal (b : Bool) (m : Int) (z : Cell) : Cell :=
  ((orient b z).1 - m, (orient b z).2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem normal_inj (b : Bool) (m : Int) : Function.Injective (normal b m) := by
  intro x y he
  apply orient_inj b
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (orient b x).1 - m = (orient b y).1 - m at hx
  change (orient b x).2 = (orient b y).2 at hy
  exact Prod.ext (by omega) hy

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem orient_box (b : Bool) (c : Cell) (p : Nat) :
    (0 ≤ (orient b c).1 ∧ (orient b c).1 < (p : Int) ∧
     0 ≤ (orient b c).2 ∧ (orient b c).2 < (p : Int)) ↔
    (0 ≤ c.1 ∧ c.1 < (p : Int) ∧ 0 ≤ c.2 ∧ c.2 < (p : Int)) := by
  cases b <;> simp [orient] <;> tauto

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem normal_adj (b : Bool) (m : Int) (x y : Cell)
    (h : |x.1-y.1| + |x.2-y.2| = 1) :
    RowParity.IAdj (normal b m x) (normal b m y) := by
  by_cases hx : 0 ≤ x.1-y.1 <;> by_cases hy : 0 ≤ x.2-y.2
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    cases b <;> simp [RowParity.IAdj, normal, orient] <;> omega
  · rw [abs_of_nonneg hx, abs_of_nonpos (by omega : x.2-y.2 ≤ 0)] at h
    cases b <;> simp [RowParity.IAdj, normal, orient] <;> omega
  · rw [abs_of_nonpos (by omega : x.1-y.1 ≤ 0), abs_of_nonneg hy] at h
    cases b <;> simp [RowParity.IAdj, normal, orient] <;> omega
  · rw [abs_of_nonpos (by omega : x.1-y.1 ≤ 0), abs_of_nonpos (by omega : x.2-y.2 ≤ 0)] at h
    cases b <;> simp [RowParity.IAdj, normal, orient] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem walk_join {s : List RowParity.ICell} {a b c : RowParity.ICell}
    (ab : RowParity.IWalk s a b) (bc : RowParity.IWalk s b c) : RowParity.IWalk s a c := by
  induction ab with
  | nil => exact bc
  | cons ha hb hstep _ ih => exact .cons ha hb hstep (ih bc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem conn_normal (s : Finset Cell) (hs : SideConnected s) (b : Bool) (m : Int) :
    RowParity.IConnected (s.toList.map (normal b m)) := by
  have liftMem (z : Cell) (hz : z ∈ s) : normal b m z ∈ s.toList.map (normal b m) :=
    List.mem_map.mpr ⟨z, by simpa using hz,rfl⟩
  have transport {x y : Cell} (hx : x ∈ s) (r : Relation.ReflTransGen
      (fun a b : Cell => a ∈ s ∧ b ∈ s ∧ |a.1-b.1| + |a.2-b.2| = 1) x y) :
      RowParity.IWalk (s.toList.map (normal b m)) (normal b m x) (normal b m y) := by
    induction r with
    | refl => exact .nil _ (liftMem _ hx)
    | @tail z w _ e ih =>
      exact walk_join ih (.cons (liftMem _ e.1) (liftMem _ e.2.1)
        (normal_adj b m z w e.2.2) (.nil _ (liftMem _ e.2.1)))
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact transport (by simpa using hu) (hs.2 u (by simpa using hu) v (by simpa using hv))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem asInt_nats (z : Cell) (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) :
    RowParity.asInt (RowParity.toCell z) = z := by
  exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def placement (vert swap : Bool) (m : Int) (a : Cell) (sx sy : Int) :
    RowParity.FullPlacement :=
  let s := if vert then sy else sx
  let t := if vert then sx else sy
  let q := orient vert a
  ⟨swap,⟨decide (s = -1), decide (t = -1),
    q.1 + s * (if swap then 0 else m), q.2 + t * (if swap then m else 0)⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem placement_eval (vert swap : Bool) (m : Int) (a : Cell) (sx sy : Int)
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) (c : Cell) :
    (placement vert swap m a sx sy).act (normal vert m c) =
      orient vert (a.1 + sx*(orient swap c).1, a.2 + sy*(orient swap c).2) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases vert <;> cases swap <;>
    simp [placement, normal, orient, RowParity.FullPlacement.act,
      RowParity.AxisPlacement.act, RowParity.AxisPlacement.row, Prod.ext_iff] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ListClaim13 : Prop :=
  ∀ (proto : List RowParity.ICell), proto.length = 13 → proto.Nodup →
    RowParity.IConnected proto → ∀ (u v : RowParity.ICell),
    u ∈ proto → v ∈ proto → u.1 = 0 → v.1 = 10 →
    (∀ c∈proto, 0 ≤ c.1 ∧ c.1 < 11) →
    (¬ ∀ c∈proto, ∀ e∈proto, c.2-e.2 ≤ 1) →
    (¬ TripleGeometry.tripleWitness proto) →
    (¬ CenterHighGeometry.centerBound proto 10) →
    ∀ (tiles : List (Fin 13)) (cells : Fin 13 → List RowParity.Cell)
      (place : Fin 13 → RowParity.FullPlacement),
      (tiles.flatMap cells).Perm (RowParity.square 13) →
      (∀ t ∈ tiles, ((cells t).map RowParity.asInt).Perm (proto.map (place t).act)) →
      False

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_13_of_list (hfinite : ListClaim13)
    (p : Nat) (tiles : Fin p → Finset Cell) (hp : p = 13)
    (hshape : ∀ i, (tiles i).card = p ∧ SideConnected (tiles i))
    (hcong : ∀ i j, Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hboard : ∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : Int) ∧ 0 ≤ z.2 ∧ z.2 < (p : Int))
    (hw : ∃ (i : Fin p) (vertical : Bool),
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → Int := fun z => if vertical then z.2 else z.1
        let r : Cell → Int := fun z => if vertical then z.1 else z.2
        q b - q a = 10 ∧
        (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
        (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2) ∧
        ¬ (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧
        ¬ (∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
          c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f) ∧
        ¬ (∃ y : Int, (∃ z ∈ tiles i, r z = y - 1) ∧ (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 10)) : False := by
  classical
  obtain ⟨root,vert,a,ha,b,hb,width,within,_spread,nflat,ntriple,h8⟩ := hw
  let m := (orient vert a).1
  let proto := (tiles root).toList.map (normal vert m)
  let ids := (Finset.univ : Finset (Fin p)).toList
  let cells : Fin p → List RowParity.Cell := fun i =>
    (tiles i).toList.map (RowParity.toCell ∘ orient vert)
  have coords (i) (z) (hz : z ∈ tiles i) :=
    (orient_box vert z p).mpr ((hboard z).mp ⟨i,hz⟩)
  have lift_exact (i) (z) (hz : z ∈ tiles i) :
      RowParity.asInt (RowParity.toCell (orient vert z)) = orient vert z :=
    asInt_nats _ (coords i z hz).1 (coords i z hz).2.2.1
  have inCells (i) (z : Cell) (hz : z ∈ tiles i) :
      RowParity.toCell (orient vert z) ∈ cells i :=
    List.mem_map.mpr ⟨z, by simpa using hz, rfl⟩
  have inCellsBack (i) (z : RowParity.Cell) (hz : z ∈ cells i) :
      orient vert (RowParity.asInt z) ∈ tiles i := by
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
    change RowParity.toCell (orient vert w) = z at he
    rw [← he, lift_exact i w (by simpa using hw), orient_involution]
    simpa using hw
  have cellND (i) : (cells i).Nodup := by
    apply nodupMapping _ _ (Finset.nodup_toList _)
    intro x hx y hy he
    exact orient_inj vert ((lift_exact i x (by simpa using hx)).symm.trans
      ((congrArg RowParity.asInt he).trans (lift_exact i y (by simpa using hy))))
  have partition : (ids.flatMap cells).Perm (RowParity.square p) := by
    refine sameMemPerm _ _ ?_ (boardNodup p) ?_
    · apply nodupFlat _ _ (Finset.nodup_toList _)
      · intro i _; exact cellND i
      · intro i _ j _ hn z hz hz'
        exact (Finset.disjoint_left.mp (hdisj i j hn)) (inCellsBack i z hz) (inCellsBack j z hz')
    · intro z
      rw [boardMem]
      constructor
      · intro hz
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
        have h := (orient_box vert (RowParity.asInt z) p).mp
          ((hboard _).mp ⟨i,inCellsBack i z hi⟩)
        simpa [RowParity.asInt] using And.intro h.2.1 h.2.2.2
      · intro hz
        have hh : 0 ≤ (RowParity.asInt z).1 ∧ (RowParity.asInt z).1 < (p : Int) ∧
                   0 ≤ (RowParity.asInt z).2 ∧ (RowParity.asInt z).2 < (p : Int) := by
          simpa [RowParity.asInt] using hz
        obtain ⟨i,hi⟩ := (hboard _).mpr ((orient_box vert (RowParity.asInt z) p).mpr hh)
        exact List.mem_flatMap.mpr ⟨i, by simp [ids], by
          simpa only [orient_involution, RowParity.toCell_asInt] using inCells i _ hi⟩
  have chooseCopies (j : Fin p) : ∃ f : RowParity.FullPlacement,
      ((cells j).map RowParity.asInt).Perm (proto.map f.act) := by
    obtain ⟨t,sx,sy,s,hx,hy,he⟩ := hcong root j
    let f := placement vert s m t sx sy
    have fe (z : Cell) : f.act (normal vert m z) =
        orient vert (t.1 + sx*(orient s z).1, t.2 + sy*(orient s z).2) :=
      placement_eval vert s m t sx sy hx hy z
    refine ⟨f, sameMemPerm _ _ ?_ ?_ ?_⟩
    · apply nodupMapping _ _ (cellND j)
      intro x _ y _ h
      simpa only [RowParity.toCell_asInt] using congrArg RowParity.toCell h
    · change (((tiles root).toList.map (normal vert m)).map f.act).Nodup
      rw [List.map_map]
      apply nodupMapping _ _ (Finset.nodup_toList _)
      intro x _ y _ h
      change f.act (normal vert m x) = f.act (normal vert m y) at h
      rw [fe x, fe y] at h
      have h := orient_inj vert h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply orient_inj s
      rcases hx with hxn | hxn <;> rcases hy with hyn | hyn <;>
        rw [hxn] at h1 <;> rw [hyn] at h2 <;>
        exact Prod.ext (by simp at h1 <;> omega) (by simp at h2 <;> omega)
    · intro z
      rw [List.map_map]
      constructor
      · intro hz
        obtain ⟨w,hw,hwz⟩ := List.mem_map.mp hz
        change RowParity.asInt (RowParity.toCell (orient vert w)) = z at hwz
        rw [lift_exact j w (by simpa using hw)] at hwz
        obtain ⟨u,hu,huEq⟩ := (he w).mp (by simpa using hw)
        exact List.mem_map.mpr ⟨normal vert m u, List.mem_map.mpr ⟨u, by simpa using hu,rfl⟩,
          (fe u).trans ((congrArg (orient vert) huEq).symm.trans hwz)⟩
      · intro hz
        obtain ⟨u,hu,hez⟩ := List.mem_map.mp hz
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
        let y := (t.1+sx*(orient s w).1,t.2+sy*(orient s w).2)
        have hym : y ∈ tiles j := (he y).mpr ⟨w, by simpa using hw,rfl⟩
        exact List.mem_map.mpr ⟨y,by simpa using hym,
          (lift_exact j y hym).trans ((fe w).symm.trans hez)⟩
  choose place ok using chooseCopies
  have widthExact : (orient vert b).1 - (orient vert a).1 = 10 := by
    cases vert <;> simpa [orient] using width
  have right : (normal vert m b).1 = 10 := by
    change (orient vert b).1 - (orient vert a).1 = _
    exact widthExact
  have bound : ∀ z ∈ proto, 0 ≤ z.1 ∧ z.1 < 11 := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    have h := within c (by simpa using hc)
    have hcBounds : (orient vert a).1 ≤ (orient vert c).1 ∧
        (orient vert c).1 ≤ (orient vert b).1 := by
      cases vert <;> simpa [orient] using h
    change 0 ≤ (orient vert c).1 - (orient vert a).1 ∧
      (orient vert c).1 - (orient vert a).1 < 11
    omega
  have liftMem (z : Cell) (hz : z∈tiles root) : normal vert m z∈proto :=
    List.mem_map.mpr ⟨z,by simpa using hz,rfl⟩
  have nflatProto : ¬ ∀ c∈proto, ∀ e∈proto, c.2-e.2 ≤ 1 := by
    intro hf
    apply nflat
    intro c hc e he
    have hce := hf _ (liftMem c hc) _ (liftMem e he)
    have hec := hf _ (liftMem e he) _ (liftMem c hc)
    cases vert <;> simp [normal,orient] at hce hec ⊢ <;> exact abs_le.mpr ⟨by omega,by omega⟩
  have ntripleProto : ¬ TripleGeometry.tripleWitness proto := by
    rintro ⟨c,hc,e,he,f,hf,hce,hcf,hef,hxe,hxf⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
    apply ntriple
    refine ⟨x,by simpa using hx,y,by simpa using hy,z,by simpa using hz,
      (fun h=>hce (congrArg (normal vert m) h)),(fun h=>hcf (congrArg (normal vert m) h)),
      (fun h=>hef (congrArg (normal vert m) h)),?_,?_⟩
    · change (orient vert x).1-m=(orient vert y).1-m at hxe
      cases vert <;> simp [orient] at hxe ⊢ <;> omega
    · change (orient vert x).1-m=(orient vert z).1-m at hxf
      cases vert <;> simp [orient] at hxf ⊢ <;> omega
  have ct (y : Int) : proto.countP (fun c => decide (c.2=y)) =
      ((tiles root).filter (fun z => (orient vert z).2=y)).card := by
    let pred : Cell → Prop := fun z => (orient vert z).2=y
    change _ = ((tiles root).filter pred).card
    dsimp [proto]
    rw [List.countP_map,List.countP_eq_length_filter]
    have hp : ((tiles root).toList.filter (fun z=>decide ((normal vert m z).2=y))).Perm
        ((tiles root).filter pred).toList := by
      apply sameMemPerm
      · exact (Finset.nodup_toList _).sublist List.filter_sublist
      · exact Finset.nodup_toList _
      · intro z
        simp only [List.mem_filter, Finset.mem_toList, Finset.mem_filter, pred, normal]
        constructor
        · rintro ⟨hz,h⟩
          exact ⟨hz,of_decide_eq_true h⟩
        · rintro ⟨hz,h⟩
          exact ⟨hz,decide_eq_true h⟩
    simpa only [Function.comp_def,Finset.length_toList] using hp.length_eq
  have h8Proto : ¬ CenterHighGeometry.centerBound proto 10 := by
    rintro ⟨y,⟨c,hc,hcy⟩,⟨e,he,hey⟩,hcard⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    apply h8
    refine ⟨y,⟨x,by simpa using hx,?_⟩,⟨z,by simpa using hz,?_⟩,?_⟩
    · cases vert <;> simpa [normal,orient] using hcy
    · cases vert <;> simpa [normal,orient] using hey
    · rw [ct y] at hcard
      cases vert <;> simpa [orient] using hcard
  subst p
  exact hfinite proto
    (by simpa [proto] using (hshape root).1)
    (nodupMapping _ _ (Finset.nodup_toList _) (fun _ _ _ _ h => normal_inj vert m h))
    (conn_normal _ (hshape root).2 vert m)
    (normal vert m a) (normal vert m b)
    (List.mem_map.mpr ⟨a, by simpa using ha, rfl⟩)
    (List.mem_map.mpr ⟨b, by simpa using hb, rfl⟩)
    (by simp [normal,m]) right bound nflatProto ntripleProto h8Proto ids cells place partition
    (fun j _ => ok j)

end Prime13CenterHighTransport

-- Specialized high center-row certificate: Mask13ShapeList
open RowParity
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapes13Literal : List (List ICell) := [[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,1),(7,2),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(7,0),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,1),(8,2),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(8,0),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,1),(9,2),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(9,0),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,1),(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,1),(7,0),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,1),(8,0),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,1),(10,2),(9,0),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(10,0),(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shapes13_eq : (shapesGoodDP 13).filter CenterHighGeometry.centerHighShape=shapes13Literal := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk0
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_0 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(1,2),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_0 : (reps13_0).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk1
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_1 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_1 : (reps13_1).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk2
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_2 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(4,2),(3,0),(3,1),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_2 : (reps13_2).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk3
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_3 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(5,1),(5,2),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_3 : (reps13_3).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk4
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_4 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(6,1),(6,2),(5,1),(4,0),(4,1),(3,1),(2,1),(1,1),(0,1)],.node 0 []⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_4 : (reps13_4).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk5
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_5 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩,⟨[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(7,1),(7,2),(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],.node 0 []⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_5 : (reps13_5).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk6
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_6 : List MaskRep := [⟨[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩,⟨[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(8,1),(8,2),(7,1),(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_6 : (reps13_6).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Chunk7
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13_7 : List MaskRep := [⟨[(10,1),(9,1),(9,2),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(10,1),(10,2),(9,1),(8,1),(7,1),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 13 [],.node 1 []]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13_7 : (reps13_7).all (verifyShiftRep 13)=true := by decide
end GeneratedMask

-- Specialized high center-row certificate: Mask13Join
open RowParity FiniteCover
namespace GeneratedMask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def reps13 : List MaskRep := reps13_0 ++ reps13_1 ++ reps13_2 ++ reps13_3 ++ reps13_4 ++ reps13_5 ++ reps13_6 ++ reps13_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ws13 : List OrbitWitness := [⟨0,⟨false,⟨false,false,0,0⟩⟩⟩,⟨0,⟨false,⟨false,true,0,2⟩⟩⟩,⟨1,⟨false,⟨false,false,0,0⟩⟩⟩,⟨2,⟨false,⟨false,false,0,0⟩⟩⟩,⟨1,⟨false,⟨false,true,0,2⟩⟩⟩,⟨2,⟨false,⟨false,true,0,2⟩⟩⟩,⟨3,⟨false,⟨false,false,0,0⟩⟩⟩,⟨4,⟨false,⟨false,false,0,0⟩⟩⟩,⟨5,⟨false,⟨false,false,0,0⟩⟩⟩,⟨3,⟨false,⟨false,true,0,2⟩⟩⟩,⟨4,⟨false,⟨false,true,0,2⟩⟩⟩,⟨5,⟨false,⟨false,true,0,2⟩⟩⟩,⟨6,⟨false,⟨false,false,0,0⟩⟩⟩,⟨7,⟨false,⟨false,false,0,0⟩⟩⟩,⟨8,⟨false,⟨false,false,0,0⟩⟩⟩,⟨9,⟨false,⟨false,false,0,0⟩⟩⟩,⟨6,⟨false,⟨false,true,0,2⟩⟩⟩,⟨7,⟨false,⟨false,true,0,2⟩⟩⟩,⟨8,⟨false,⟨false,true,0,2⟩⟩⟩,⟨9,⟨false,⟨false,true,0,2⟩⟩⟩,⟨10,⟨false,⟨false,false,0,0⟩⟩⟩,⟨11,⟨false,⟨false,false,0,0⟩⟩⟩,⟨12,⟨false,⟨false,false,0,0⟩⟩⟩,⟨13,⟨false,⟨false,false,0,0⟩⟩⟩,⟨14,⟨false,⟨false,false,0,0⟩⟩⟩,⟨10,⟨false,⟨false,true,0,2⟩⟩⟩,⟨11,⟨false,⟨false,true,0,2⟩⟩⟩,⟨12,⟨false,⟨false,true,0,2⟩⟩⟩,⟨13,⟨false,⟨false,true,0,2⟩⟩⟩,⟨14,⟨false,⟨false,true,0,2⟩⟩⟩,⟨15,⟨false,⟨false,false,0,0⟩⟩⟩,⟨16,⟨false,⟨false,false,0,0⟩⟩⟩,⟨17,⟨false,⟨false,false,0,0⟩⟩⟩,⟨18,⟨false,⟨false,false,0,0⟩⟩⟩,⟨19,⟨false,⟨true,true,10,2⟩⟩⟩,⟨14,⟨false,⟨true,true,10,2⟩⟩⟩,⟨15,⟨false,⟨false,true,0,2⟩⟩⟩,⟨16,⟨false,⟨false,true,0,2⟩⟩⟩,⟨17,⟨false,⟨false,true,0,2⟩⟩⟩,⟨18,⟨false,⟨false,true,0,2⟩⟩⟩,⟨19,⟨false,⟨true,false,10,0⟩⟩⟩,⟨14,⟨false,⟨true,false,10,0⟩⟩⟩,⟨20,⟨false,⟨false,false,0,0⟩⟩⟩,⟨21,⟨false,⟨false,false,0,0⟩⟩⟩,⟨22,⟨false,⟨false,false,0,0⟩⟩⟩,⟨23,⟨false,⟨true,true,10,2⟩⟩⟩,⟨18,⟨false,⟨true,true,10,2⟩⟩⟩,⟨13,⟨false,⟨true,true,10,2⟩⟩⟩,⟨9,⟨false,⟨true,true,10,2⟩⟩⟩,⟨20,⟨false,⟨false,true,0,2⟩⟩⟩,⟨21,⟨false,⟨false,true,0,2⟩⟩⟩,⟨22,⟨false,⟨false,true,0,2⟩⟩⟩,⟨23,⟨false,⟨true,false,10,0⟩⟩⟩,⟨18,⟨false,⟨true,false,10,0⟩⟩⟩,⟨13,⟨false,⟨true,false,10,0⟩⟩⟩,⟨9,⟨false,⟨true,false,10,0⟩⟩⟩,⟨24,⟨false,⟨false,false,0,0⟩⟩⟩,⟨25,⟨false,⟨false,false,0,0⟩⟩⟩,⟨26,⟨false,⟨true,true,10,2⟩⟩⟩,⟨22,⟨false,⟨true,true,10,2⟩⟩⟩,⟨17,⟨false,⟨true,true,10,2⟩⟩⟩,⟨12,⟨false,⟨true,true,10,2⟩⟩⟩,⟨8,⟨false,⟨true,true,10,2⟩⟩⟩,⟨5,⟨false,⟨true,true,10,2⟩⟩⟩,⟨24,⟨false,⟨false,true,0,2⟩⟩⟩,⟨25,⟨false,⟨false,true,0,2⟩⟩⟩,⟨26,⟨false,⟨true,false,10,0⟩⟩⟩,⟨22,⟨false,⟨true,false,10,0⟩⟩⟩,⟨17,⟨false,⟨true,false,10,0⟩⟩⟩,⟨12,⟨false,⟨true,false,10,0⟩⟩⟩,⟨8,⟨false,⟨true,false,10,0⟩⟩⟩,⟨5,⟨false,⟨true,false,10,0⟩⟩⟩,⟨27,⟨false,⟨false,false,0,0⟩⟩⟩,⟨28,⟨false,⟨true,true,10,2⟩⟩⟩,⟨25,⟨false,⟨true,true,10,2⟩⟩⟩,⟨21,⟨false,⟨true,true,10,2⟩⟩⟩,⟨16,⟨false,⟨true,true,10,2⟩⟩⟩,⟨11,⟨false,⟨true,true,10,2⟩⟩⟩,⟨7,⟨false,⟨true,true,10,2⟩⟩⟩,⟨4,⟨false,⟨true,true,10,2⟩⟩⟩,⟨2,⟨false,⟨true,true,10,2⟩⟩⟩,⟨27,⟨false,⟨false,true,0,2⟩⟩⟩,⟨28,⟨false,⟨true,false,10,0⟩⟩⟩,⟨25,⟨false,⟨true,false,10,0⟩⟩⟩,⟨21,⟨false,⟨true,false,10,0⟩⟩⟩,⟨16,⟨false,⟨true,false,10,0⟩⟩⟩,⟨11,⟨false,⟨true,false,10,0⟩⟩⟩,⟨7,⟨false,⟨true,false,10,0⟩⟩⟩,⟨4,⟨false,⟨true,false,10,0⟩⟩⟩,⟨2,⟨false,⟨true,false,10,0⟩⟩⟩,⟨29,⟨false,⟨true,true,10,2⟩⟩⟩,⟨27,⟨false,⟨true,true,10,2⟩⟩⟩,⟨24,⟨false,⟨true,true,10,2⟩⟩⟩,⟨20,⟨false,⟨true,true,10,2⟩⟩⟩,⟨15,⟨false,⟨true,true,10,2⟩⟩⟩,⟨10,⟨false,⟨true,true,10,2⟩⟩⟩,⟨6,⟨false,⟨true,true,10,2⟩⟩⟩,⟨3,⟨false,⟨true,true,10,2⟩⟩⟩,⟨1,⟨false,⟨true,true,10,2⟩⟩⟩,⟨0,⟨false,⟨true,true,10,2⟩⟩⟩,⟨29,⟨false,⟨true,false,10,0⟩⟩⟩,⟨27,⟨false,⟨true,false,10,0⟩⟩⟩,⟨24,⟨false,⟨true,false,10,0⟩⟩⟩,⟨20,⟨false,⟨true,false,10,0⟩⟩⟩,⟨15,⟨false,⟨true,false,10,0⟩⟩⟩,⟨10,⟨false,⟨true,false,10,0⟩⟩⟩,⟨6,⟨false,⟨true,false,10,0⟩⟩⟩,⟨3,⟨false,⟨true,false,10,0⟩⟩⟩,⟨1,⟨false,⟨true,false,10,0⟩⟩⟩,⟨0,⟨false,⟨true,false,10,0⟩⟩⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_reps13 : (reps13).all (verifyShiftRep 13)=true := by
  simp only [reps13, List.all_append, ok13_0, ok13_1, ok13_2, ok13_3, ok13_4, ok13_5, ok13_6, ok13_7, Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered13 : orbitCheck shapes13Literal reps13 ws13=true := by decide
end GeneratedMask

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H2_R1_H4_R1.H4 := by
  apply Prime13CenterHighTransport.exact_13_of_list
  intro proto size nd conn u v hu hv left right bound nflat ntriple h8 tiles cells place partition copies
  exact CenterHighGeometry.no_centerhigh_width11 GeneratedMask.shapes13Literal
    GeneratedMask.reps13 GeneratedMask.ws13 GeneratedMask.shapes13_eq
    GeneratedMask.all_reps13 GeneratedMask.covered13 proto size nd conn u v hu hv
    left right bound nflat ntriple h8 tiles cells place partition copies
