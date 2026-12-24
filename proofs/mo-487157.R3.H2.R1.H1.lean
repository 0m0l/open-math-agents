import OMAReductions.R_mo_487157_R3_H2_R1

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

namespace MorningLongTile
open OMA.S_mo_487157
open Classical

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

private theorem boardMem (p : Nat) (c : RowParity.Cell) :
    c ∈ RowParity.square p ↔ c.1 < p ∧ c.2 < p := by
  rcases c with ⟨x,y⟩
  simp [RowParity.square, List.mem_flatMap]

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

private theorem sameMemPerm {α : Type} [DecidableEq α] (s t : List α)
    (ns : s.Nodup) (nt : t.Nodup) (h : ∀ a, a∈s ↔ a∈t) : s.Perm t := by
  exact (List.perm_ext_iff_of_nodup ns nt).mpr h

private def orient (b : Bool) (z : Cell) : Cell := if b then (z.2,z.1) else z
private theorem orient_involution (b : Bool) (x : Cell) : orient b (orient b x) = x := by
  cases b <;> cases x <;> rfl
private theorem orient_inj (b : Bool) : Function.Injective (orient b) := by
  intro x y he
  simpa only [orient_involution] using congrArg (orient b) he
private def normal (b : Bool) (m : Int) (z : Cell) : Cell :=
  ((orient b z).1 - m, (orient b z).2)
private theorem normal_inj (b : Bool) (m : Int) : Function.Injective (normal b m) := by
  intro x y he
  apply orient_inj b
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (orient b x).1 - m = (orient b y).1 - m at hx
  change (orient b x).2 = (orient b y).2 at hy
  exact Prod.ext (by omega) hy

private theorem orient_box (b : Bool) (c : Cell) (p : Nat) :
    (0 ≤ (orient b c).1 ∧ (orient b c).1 < (p : Int) ∧
     0 ≤ (orient b c).2 ∧ (orient b c).2 < (p : Int)) ↔
    (0 ≤ c.1 ∧ c.1 < (p : Int) ∧ 0 ≤ c.2 ∧ c.2 < (p : Int)) := by
  cases b <;> simp [orient] <;> tauto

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

private theorem walk_join {s : List RowParity.ICell} {a b c : RowParity.ICell}
    (ab : RowParity.IWalk s a b) (bc : RowParity.IWalk s b c) : RowParity.IWalk s a c := by
  induction ab with
  | nil => exact bc
  | cons ha hb hstep _ ih => exact .cons ha hb hstep (ih bc)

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

private theorem asInt_nats (z : Cell) (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) :
    RowParity.asInt (RowParity.toCell z) = z := by
  exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

private def placement (vert swap : Bool) (m : Int) (a : Cell) (sx sy : Int) :
    RowParity.FullPlacement :=
  let s := if vert then sy else sx
  let t := if vert then sx else sy
  let q := orient vert a
  ⟨swap,⟨decide (s = -1), decide (t = -1),
    q.1 + s * (if swap then 0 else m), q.2 + t * (if swap then m else 0)⟩⟩

private theorem placement_eval (vert swap : Bool) (m : Int) (a : Cell) (sx sy : Int)
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) (c : Cell) :
    (placement vert swap m a sx sy).act (normal vert m c) =
      orient vert (a.1 + sx*(orient swap c).1, a.2 + sy*(orient swap c).2) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases vert <;> cases swap <;>
    simp [placement, normal, orient, RowParity.FullPlacement.act,
      RowParity.AxisPlacement.act, RowParity.AxisPlacement.row, Prod.ext_iff] <;> omega

theorem exact_long_tile
    (p : Nat) (tiles : Fin p → Finset Cell) (hp : Odd p)
    (hshape : ∀ i, (tiles i).card = p ∧ SideConnected (tiles i))
    (hcong : ∀ i j, Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hboard : ∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : Int) ∧ 0 ≤ z.2 ∧ z.2 < (p : Int))
    (hw : ∃ (i : Fin p) (vertical : Bool) (d : Nat), 0 < d ∧ 2*d*d + 6*d < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → Int := fun z => if vertical then z.2 else z.1
        q b - q a = (p : Int) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) : False := by
  classical
  obtain ⟨root,vert,d,dp,dl,a,ha,b,hb,width,within⟩ := hw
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
        exact Prod.ext (by simp at h1; omega) (by simp at h2; omega)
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
  have odd : p % 2 = 1 := Nat.odd_iff.mp hp
  have dp' : d + 1 ≤ p := by omega
  have widthExact : (orient vert b).1 - (orient vert a).1 = (p : Int) - d - 1 := by
    cases vert <;> simpa [orient] using width
  have right : (normal vert m b).1 = (p-d-1 : Nat) := by
    change (orient vert b).1 - (orient vert a).1 = _
    rw [widthExact, Nat.cast_sub (by omega : 1 ≤ p-d), Nat.cast_sub (by omega : d ≤ p)] <;> rfl
  have bound : ∀ z ∈ proto, 0 ≤ z.1 ∧ z.1 < (p-d : Nat) := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    have h := within c (by simpa using hc)
    have hcBounds : (orient vert a).1 ≤ (orient vert c).1 ∧
        (orient vert c).1 ≤ (orient vert b).1 := by
      cases vert <;> simpa [orient] using h
    change 0 ≤ (orient vert c).1 - (orient vert a).1 ∧
      (orient vert c).1 - (orient vert a).1 < (p-d : Nat)
    rw [Nat.cast_sub (by omega : d ≤ p)]
    omega
  exact RowParity.no_d4_long_polyomino p d odd dp dl proto
    (by simpa [proto] using (hshape root).1)
    (nodupMapping _ _ (Finset.nodup_toList _) (fun _ _ _ _ h => normal_inj vert m h))
    (conn_normal _ (hshape root).2 vert m)
    (normal vert m a) (normal vert m b)
    (List.mem_map.mpr ⟨a, by simpa using ha, rfl⟩)
    (List.mem_map.mpr ⟨b, by simpa using hb, rfl⟩)
    (by simp [normal,m]) right bound ids cells place (by simp [ids]) partition
    (fun j _ => ok j)

end MorningLongTile

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1.H1 := by
  exact MorningLongTile.exact_long_tile
