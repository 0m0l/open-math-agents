import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace GridCut
abbrev Cell := ℤ × ℤ
abbrev Edge := Cell × Cell

def Adj (a b : Cell) : Prop :=
  |a.1-b.1|+|a.2-b.2|=1

def sig (b : Bool) : ℤ := if b then -1 else 1

theorem sig_sq (b : Bool) : sig b * sig b = 1 := by cases b <;> decide

theorem bool_eq_of_true_iff {a b : Bool} (h : (a=true ↔ b=true)) : a=b := by
  cases a <;> cases b <;> simp_all

def Quad (z a : Cell) : Bool := decide (z.1 < a.1 ∧ a.2 < z.2)

def V (z : Cell) (e : Edge) : Bool := decide (
  z.1 < e.1.1 ∧ z.1 < e.2.1 ∧
  ((e.1.2 < z.2 ∧ z.2 ≤ e.2.2) ∨
    (e.2.2 < z.2 ∧ z.2 ≤ e.1.2)))

def H (z : Cell) (e : Edge) : Bool := decide (
  e.1.2 < z.2 ∧ e.2.2 < z.2 ∧
  ((e.1.1 ≤ z.1 ∧ z.1 < e.2.1) ∨
    (e.2.1 ≤ z.1 ∧ z.1 < e.1.1)))

theorem adj_cases (a b : Cell) (h : Adj a b) :
    (a.1 = b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
    (a.2 = b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1)) := by
  unfold Adj at h
  by_cases hx : 0 ≤ a.1-b.1 <;> by_cases hy : 0 ≤ a.2-b.2
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    omega
  · rw [abs_of_nonneg hx, abs_of_nonpos (by omega : a.2-b.2≤0)] at h
    omega
  · rw [abs_of_nonpos (by omega : a.1-b.1≤0), abs_of_nonneg hy] at h
    omega
  · rw [abs_of_nonpos (by omega : a.1-b.1≤0),
      abs_of_nonpos (by omega : a.2-b.2≤0)] at h
    omega

/-- Boundary of the southeast quadrant is the two rays; a grid edge
cannot cross both. -/
theorem cut_identity (z a b : Cell) (ha : Adj a b) :
    sig (V z (a,b)) * sig (H z (a,b)) =
      sig (Quad z a) * sig (Quad z b) := by
  rcases adj_cases a b ha with ⟨hx,_⟩|⟨hy,_⟩
  · unfold V H Quad sig
    simp only [hx, decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega
  · unfold V H Quad sig
    simp only [hy, decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega

/-- Moving one step east through a point not on the walk cannot change
the vertical ray parity. -/
theorem V_east (z a b : Cell) (ha : Adj a b)
    (h1 : a.1 ≠ z.1+1 ∨ a.2 ≠ z.2)
    (h2 : b.1 ≠ z.1+1 ∨ b.2 ≠ z.2) :
    V z (a,b) = V (z.1+1,z.2) (a,b) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold V
    simp only [hx]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  · unfold V
    simp only [hy]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega

/-- Moving one step north through a point not on the walk cannot change
the horizontal ray parity. -/
theorem H_north (z a b : Cell) (ha : Adj a b)
    (h1 : a.1 ≠ z.1 ∨ a.2 ≠ z.2)
    (h2 : b.1 ≠ z.1 ∨ b.2 ≠ z.2) :
    H z (a,b) = H (z.1,z.2+1) (a,b) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold H
    simp only [hx]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  · unfold H
    simp only [hy]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega

end GridCut


namespace GridCut

def prodRay (f : Edge→Bool) (l : List Edge) : ℤ := (l.map (fun e => sig (f e))).prod

def prodCut (f : Cell→Bool) (l : List Edge) : ℤ :=
  (l.map (fun e => sig (f e.1)*sig (f e.2))).prod

theorem prodRay_square (f : Edge→Bool) (l : List Edge) :
    prodRay f l * prodRay f l = 1 := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    simp only [prodRay, List.map_cons, List.prod_cons] at *
    rw [mul_mul_mul_comm, sig_sq, ih, one_mul]

theorem prod_cut_identity (l : List Edge) (z : Cell)
    (hadj : ∀ e∈l, Adj e.1 e.2) :
    prodRay (V z) l * prodRay (H z) l = prodCut (Quad z) l := by
  induction l with
  | nil => simp [prodRay,prodCut]
  | cons e l ih =>
    have he := cut_identity z e.1 e.2 (hadj e (by simp))
    have ht := ih (fun a ha => hadj a (by simp [ha]))
    simp only [prodRay,prodCut,List.map_cons,List.prod_cons] at *
    rw [mul_mul_mul_comm, he, ht]

structure Chain (a b : Cell) where
  edges : List Edge
  valid : ∀ e∈edges, Adj e.1 e.2
  telescoping : ∀ f : Cell→Bool, prodCut f edges = sig (f a)*sig (f b)

def Chain.nil (a : Cell) : Chain a a where
  edges := []
  valid := by simp
  telescoping := by intro f; simp [prodCut,sig_sq]

def Chain.single (a b : Cell) (h : Adj a b) : Chain a b where
  edges := [(a,b)]
  valid := by intro e he; simp at he; subst e; exact h
  telescoping := by intro f; simp [prodCut]

def Chain.append {a b c : Cell} (A : Chain a b) (B : Chain b c) : Chain a c where
  edges := A.edges ++ B.edges
  valid := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact A.valid e h
    · exact B.valid e h
  telescoping := by
    intro f
    unfold prodCut
    rw [List.map_append,List.prod_append]
    change prodCut f A.edges * prodCut f B.edges = _
    rw [A.telescoping,B.telescoping]
    calc
      _ = (sig (f b)*sig (f b))*(sig (f a)*sig (f c)) := by ring
      _ = _ := by rw [sig_sq,one_mul]

theorem closed_ray_eq {a : Cell} (C : Chain a a) (z : Cell) :
    prodRay (V z) C.edges = prodRay (H z) C.edges := by
  have hp := prod_cut_identity C.edges z C.valid
  rw [C.telescoping,sig_sq] at hp
  calc
    _ = prodRay (V z) C.edges *
        (prodRay (V z) C.edges * prodRay (H z) C.edges) := by rw [hp,mul_one]
    _ = (prodRay (V z) C.edges * prodRay (V z) C.edges) *
        prodRay (H z) C.edges := by rw [mul_assoc]
    _ = _ := by rw [prodRay_square,one_mul]

def Avoid {a b : Cell} (C : Chain a b) (z : Cell) : Prop :=
  ∀ e∈C.edges, e.1≠z ∧ e.2≠z

theorem prodRay_congr (l : List Edge) (f g : Edge→Bool)
    (h : ∀ e∈l, f e = g e) : prodRay f l = prodRay g l := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [h e (by simp), ih (fun e he => h e (by simp [he]))]

theorem chain_V_east {a b : Cell} (C : Chain a b) (z : Cell)
    (h : Avoid C (z.1+1,z.2)) :
    prodRay (V z) C.edges = prodRay (V (z.1+1,z.2)) C.edges := by
  apply prodRay_congr
  intro e he
  obtain ⟨h1,h2⟩ := h e he
  apply V_east z e.1 e.2 (C.valid e he)
  · by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  · by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)

theorem chain_H_north {a b : Cell} (C : Chain a b) (z : Cell)
    (h : Avoid C z) :
    prodRay (H z) C.edges = prodRay (H (z.1,z.2+1)) C.edges := by
  apply prodRay_congr
  intro e he
  obtain ⟨h1,h2⟩ := h e he
  apply H_north z e.1 e.2 (C.valid e he)
  · by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  · by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)

theorem closed_ray_step {a : Cell} (C : Chain a a) (z w : Cell)
    (ha : Adj z w) (hz : Avoid C z) (hw : Avoid C w) :
    prodRay (V z) C.edges = prodRay (V w) C.edges := by
  rcases adj_cases z w ha with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
  · have hEq : w = (z.1,z.2+1) := Prod.ext hx.symm hy.symm
    have h := chain_H_north C z hz
    rw [← hEq] at h
    rw [closed_ray_eq,closed_ray_eq]
    exact h
  · have hEq : z = (w.1,w.2+1) := Prod.ext hx hy.symm
    have h := chain_H_north C w hw
    rw [← hEq] at h
    rw [closed_ray_eq,closed_ray_eq]
    exact h.symm
  · have hEq : w = (z.1+1,z.2) := Prod.ext hx.symm hy.symm
    have h := chain_V_east C z (hEq ▸ hw)
    rw [← hEq] at h
    exact h
  · have hEq : z = (w.1+1,w.2) := Prod.ext hx.symm hy
    have h := chain_V_east C w (hEq ▸ hz)
    rw [← hEq] at h
    exact h.symm

end GridCut


namespace GridCut

def On {a b : Cell} (C : Chain a b) (P : Cell→Prop) : Prop :=
  ∀ e∈C.edges, P e.1 ∧ P e.2

theorem on_mono {a b : Cell} {C : Chain a b} {P Q : Cell→Prop}
    (h : On C P) (hPQ : ∀ z, P z → Q z) : On C Q := by
  intro e he
  exact ⟨hPQ _ (h e he).1, hPQ _ (h e he).2⟩

theorem on_append {a b c : Cell} {A : Chain a b} {B : Chain b c} {P : Cell→Prop}
    (ha : On A P) (hb : On B P) : On (A.append B) P := by
  intro e he
  change e∈A.edges++B.edges at he
  rcases List.mem_append.mp he with h|h
  · exact ha e h
  · exact hb e h

theorem on_single {a b : Cell} (h : Adj a b) {P : Cell→Prop}
    (ha : P a) (hb : P b) : On (Chain.single a b h) P := by
  intro e he
  change e∈[(a,b)] at he
  simp at he
  subst e
  exact ⟨ha,hb⟩

theorem chain_of_walk {P : Cell→Prop} {a b : Cell}
    (h : Relation.ReflTransGen (fun a b : Cell => P a ∧ P b ∧ Adj a b) a b) :
    ∃ C : Chain a b, On C P := by
  induction h with
  | refl =>
    exact ⟨Chain.nil a, by intro e he; simp [Chain.nil] at he⟩
  | @tail z w _ e ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C.append (Chain.single z w e.2.2), on_append hC (on_single e.2.2 e.1 e.2.1)⟩

end GridCut

namespace GridCut

theorem prodRay_one (l : List Edge) (f : Edge→Bool)
    (h : ∀ e∈l, f e=false) : prodRay f l=1 := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [he,ht]
    rfl

def markV (a b z : Cell) : Bool := decide (z.2=0 ∧ a.1≤z.1 ∧ z.1<b.1)
def markH (a b z : Cell) : Bool := decide (a.1≤z.1 ∧ z.1<b.1)
def adjV {a b : Cell} (C : Chain a b) (z : Cell) : ℤ :=
  prodRay (V z) C.edges * sig (markV a b z)
def adjH {a b : Cell} (C : Chain a b) (z : Cell) : ℤ :=
  prodRay (H z) C.edges * sig (markH a b z)

/-- Analytic correction for a path closed outside bottom wall (same side)
or around bottom-left corner. No straight-chain construction needed. -/
theorem endpoint_marks (a b z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0) (hzx : 0≤z.1) (hzy : 0≤z.2) :
    (sig (Quad z a)*sig (Quad z b)) *
       (sig (markV a b z)*sig (markH a b z)) = 1 := by
  unfold Quad markV markH sig
  simp only [decide_eq_true_eq]
  split_ifs <;> norm_num at * <;> omega

theorem adj_ray_eq {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0) (hzx : 0≤z.1) (hzy : 0≤z.2) :
    adjV C z = adjH C z := by
  have hp := prod_cut_identity C.edges z C.valid
  rw [C.telescoping] at hp
  have he : adjV C z * adjH C z = 1 := by
    unfold adjV adjH
    rw [mul_mul_mul_comm,hp]
    exact endpoint_marks a b z ha hb hab hside hzx hzy
  have hs : adjV C z * adjV C z = 1 := by
    unfold adjV
    rw [mul_mul_mul_comm,prodRay_square,sig_sq,mul_one]
  calc
    _ = adjV C z * (adjV C z * adjH C z) := by rw [he,mul_one]
    _ = (adjV C z * adjV C z) * adjH C z := by rw [mul_assoc]
    _ = _ := by rw [hs,one_mul]

theorem markV_east (a b z : Cell)
    (ha : a.2=0 ∨ a.1=0) (hb : b.2=0) (hz : 0≤z.1)
    (h1 : (z.1+1,z.2) ≠ a) (h2 : (z.1+1,z.2) ≠ b) :
    markV a b z = markV a b (z.1+1,z.2) := by
  have h1' : z.1+1≠a.1 ∨ z.2≠a.2 := by
    by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  have h2' : z.1+1≠b.1 ∨ z.2≠b.2 := by
    by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)
  unfold markV
  apply bool_eq_of_true_iff
  simp only [decide_eq_true_eq]
  omega

def Good {a b : Cell} (C : Chain a b) (z : Cell) : Prop :=
  0≤z.1 ∧ 0≤z.2 ∧ z≠a ∧ z≠b ∧ Avoid C z

theorem adj_east {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : a.2=0 ∨ a.1=0) (hb : b.2=0)
    (hz : Good C z) (hw : Good C (z.1+1,z.2)) :
    adjV C z = adjV C (z.1+1,z.2) := by
  unfold adjV
  rw [chain_V_east C z hw.2.2.2.2, markV_east a b z ha hb hz.1 hw.2.2.1 hw.2.2.2.1]

theorem adj_north {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0)
    (hz : Good C z) (hw : Good C (z.1,z.2+1)) :
    adjV C z = adjV C (z.1,z.2+1) := by
  rw [adj_ray_eq C z ha hb hab hside hz.1 hz.2.1,
      adj_ray_eq C (z.1,z.2+1) ha hb hab hside hw.1 hw.2.1]
  unfold adjH
  rw [chain_H_north C z hz.2.2.2.2]
  rfl

theorem adj_step {a b : Cell} (C : Chain a b) (z w : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0)
    (hadj : Adj z w) (hz : Good C z) (hw : Good C w) :
    adjV C z = adjV C w := by
  rcases adj_cases z w hadj with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
  · have he : w=(z.1,z.2+1) := Prod.ext hx.symm hy.symm
    exact he ▸ adj_north C z ha hb hab hside hz (he ▸ hw)
  · have he : z=(w.1,w.2+1) := Prod.ext hx hy.symm
    exact he ▸ (adj_north C w ha hb hab hside hw (he ▸ hz)).symm
  · have he : w=(z.1+1,z.2) := Prod.ext hx.symm hy.symm
    exact he ▸ adj_east C z hside hb hz (he ▸ hw)
  · have he : z=(w.1+1,w.2) := Prod.ext hx.symm hy
    exact he ▸ (adj_east C w hside hb hw (he ▸ hz)).symm

theorem gap_mark {a b : Cell} (C : Chain a b) (g : ℤ)
    (h : On C (fun z => 0≤z.2)) (hg : a.1≤g ∧ g<b.1) :
    adjV C (g,0) = -1 := by
  have hV : prodRay (V (g,0)) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold V
    simp
    omega
  unfold adjV markV
  rw [hV]
  simp [sig,hg.1,hg.2]

theorem adj_above {a b : Cell} (C : Chain a b) (z : Cell)
    (h : On C (fun x => x.2<z.2)) (hz : 0<z.2) :
    adjV C z=1 := by
  have hV : prodRay (V z) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold V
    simp
    omega
  unfold adjV markV
  rw [hV]
  simp [sig,ne_of_gt hz]

theorem adj_right {a b : Cell} (C : Chain a b) (z : Cell)
    (h : On C (fun x => x.1≤z.1)) (hz : b.1≤z.1) :
    adjV C z=1 := by
  have hV : prodRay (V z) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold V
    simp
    omega
  unfold adjV markV
  rw [hV]
  simp [sig,not_lt_of_ge hz]

theorem adj_left {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0) (hzx : 0≤z.1) (hzy : 0≤z.2)
    (h : On C (fun x => z.1<x.1)) (hz : z.1<a.1) :
    adjV C z=1 := by
  rw [adj_ray_eq C z ha hb hab hside hzx hzy]
  have hH : prodRay (H z) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold H
    simp
    omega
  unfold adjH markH
  rw [hH]
  simp [sig,not_le_of_gt hz]

end GridCut


namespace GridCut

def Board (p : ℕ) (z : Cell) : Prop :=
  0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ)

/-- Bottom contact gap or missing bottom-left corner traps a component
strictly smaller in both bbox dimensions than a congruent tile.
The common maximum-span hypothesis is automatic from D4 congruence. -/
theorem no_bottom_gap_or_corner
    {p : ℕ} (tiles : Fin p → Finset Cell) (i : Fin p)
    (ht : ∀ j, ∀ a∈tiles j, ∀ b∈tiles j,
      Relation.ReflTransGen (fun a b : Cell => a∈tiles j ∧ b∈tiles j ∧ Adj a b) a b)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ j, z∈tiles j) ↔ Board p z)
    (l r t : ℤ)
    (_hl : 0≤l) (_hr : r<(p:ℤ)) (htop : t+1<(p:ℤ))
    (hsideRoom : 0<l ∨ r+1<(p:ℤ))
    (hbox : ∀ z∈tiles i, l≤z.1 ∧ z.1≤r ∧ 0≤z.2 ∧ z.2≤t)
    (hspan : ∀ j, ∃ u∈tiles j, ∃ v∈tiles j,
      max (r-l) t ≤ |u.1-v.1| ∨ max (r-l) t ≤ |u.2-v.2|)
    (a b : Cell) (ha : a∈tiles i) (hb' : b∈tiles i)
    (haby : b.2=0) (habx : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0)
    (g : ℤ) (hga : a.1≤g) (hgb : g<b.1)
    (hgB : Board p (g,0)) :
    (g,0)∈tiles i := by
  by_contra hg
  obtain ⟨C,hC⟩ := chain_of_walk (ht i a ha b hb')
  have haya : 0≤a.2 := (hbox a ha).2.2.1
  let Q : Cell→Prop := fun z => Board p z ∧ z∉tiles i ∧ adjV C z = -1
  have hgood : ∀ z, Board p z → z∉tiles i → Good C z := by
    intro z hz hn
    refine ⟨hz.1,hz.2.2.1,?_,?_,?_⟩
    · intro he
      exact hn (he ▸ ha)
    · intro he
      exact hn (he ▸ hb')
    · intro e he
      exact ⟨fun heq => hn (heq ▸ (hC e he).1),
        fun heq => hn (heq ▸ (hC e he).2)⟩
  have hQgap : Q (g,0) := by
    refine ⟨hgB,hg,gap_mark C g ?_ ⟨hga,hgb⟩⟩
    exact on_mono hC (fun z hz => (hbox z hz).2.2.1)
  have hclose : ∀ z, Q z → ∀ w, Board p w → w∉tiles i → Adj z w → Q w := by
    intro z hz w hw hn hadj
    refine ⟨hw,hn,?_⟩
    exact (adj_step C z w haya haby habx hside hadj (hgood z hz.1 hz.2.1)
      (hgood w hw hn)).symm.trans hz.2.2
  have hQbox : ∀ z, Q z → l≤z.1 ∧ z.1≤r ∧ 0≤z.2 ∧ z.2≤t := by
    intro z hz
    have hB := hz.1
    have hV := hz.2.2
    refine ⟨?_,?_,hB.2.2.1,?_⟩
    · by_contra! hn
      have he := adj_left C z haya haby habx hside hB.1 hB.2.2.1
        (on_mono hC (fun x hx => by have hh := hbox x hx; omega))
        (by have hh := hbox a ha; omega)
      omega
    · by_contra! hn
      have he := adj_right C z
        (on_mono hC (fun x hx => by have hh := hbox x hx; omega))
        (by have hh := hbox b hb'; omega)
      omega
    · by_contra! hn
      have he := adj_above C z
        (on_mono hC (fun x hx => by have hh := hbox x hx; omega))
        (by have hh := hbox a ha; omega)
      omega
  have hQt : ∀ z, Q z → z.2<t := by
    intro z hz
    have hx := hQbox z hz
    by_contra! hn
    have hEq : z.2=t := by omega
    let w : Cell := (z.1,z.2+1)
    have hB : Board p w := by
      have h := hz.1
      unfold Board w at *
      omega
    have hN : w∉tiles i := by
      intro hw
      have h := hbox w hw
      dsimp [w] at h
      omega
    have hA : Adj z w := by simp [Adj,w]
    have hQw := hQbox w (hclose z hz w hB hN hA)
    dsimp [w] at hQw
    omega
  have hQl : 0<l → ∀ z, Q z → l<z.1 := by
    intro hl' z hz
    have hx := hQbox z hz
    by_contra! hn
    let w : Cell := (z.1-1,z.2)
    have hB : Board p w := by
      have h := hz.1
      unfold Board w at *
      omega
    have hN : w∉tiles i := by
      intro hw
      have h := hbox w hw
      dsimp [w] at h
      omega
    have hA : Adj z w := by simp [Adj,w]
    have hQw := hQbox w (hclose z hz w hB hN hA)
    dsimp [w] at hQw
    omega
  have hQr : r+1<(p:ℤ) → ∀ z, Q z → z.1<r := by
    intro hr' z hz
    have hx := hQbox z hz
    by_contra! hn
    let w : Cell := (z.1+1,z.2)
    have hB : Board p w := by
      have h := hz.1
      unfold Board w at *
      omega
    have hN : w∉tiles i := by
      intro hw
      have h := hbox w hw
      dsimp [w] at h
      omega
    have hA : Adj z w := by simp [Adj,w]
    have hQw := hQbox w (hclose z hz w hB hN hA)
    dsimp [w] at hQw
    omega
  have hsmall (u v : Cell) (hu : Q u) (hv : Q v) :
      |u.1-v.1| < max (r-l) t ∧ |u.2-v.2| < max (r-l) t := by
    have huB := hQbox u hu
    have hvB := hQbox v hv
    have huT := hQt u hu
    have hvT := hQt v hv
    have hx : |u.1-v.1| < r-l := by
      rcases hsideRoom with h|h
      · have huL := hQl h u hu
        have hvL := hQl h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
      · have huR := hQr h u hu
        have hvR := hQr h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
    have hy : |u.2-v.2| < t := by
      by_cases hs : 0≤u.2-v.2
      · rw [abs_of_nonneg hs]; omega
      · rw [abs_of_nonpos (by omega : u.2-v.2≤0)]; omega
    exact ⟨hx.trans_le (le_max_left _ _),hy.trans_le (le_max_right _ _)⟩
  obtain ⟨j,hj⟩ := (hb (g,0)).mpr hgB
  have hji : j≠i := by
    intro he
    exact hg (he ▸ hj)
  have hwhole : ∀ z∈tiles j, Q z := by
    intro z hz
    have hwalk := ht j (g,0) hj z hz
    induction hwalk with
    | refl => exact hQgap
    | @tail u v _ e ih =>
      exact hclose u (ih e.1) v ((hb v).mp ⟨j,e.2.1⟩)
        (fun hvi => (Finset.disjoint_left.mp (hd j i hji)) e.2.1 hvi) e.2.2
  obtain ⟨u,hu,v,hv,hs⟩ := hspan j
  have h := hsmall u v (hwhole u hu) (hwhole v hv)
  omega

end GridCut


-- Verified complete general bottom gap/corner theorem, Lean4.33.1 pinned Mathlib,
-- -DwarningAsError=true direct stdin exit0, standard axioms only.


namespace GridCut

def axisValue (v : Bool) (z : Cell) : ℤ := if v then z.2 else z.1

def Connected (P : Finset Cell) : Prop :=
  ∀ a∈P, ∀ b∈P,
    Relation.ReflTransGen (fun a b : Cell => a∈P ∧ b∈P ∧ Adj a b) a b

def Straight (P : Finset Cell) : Prop :=
  (∃ x:ℤ, ∀ z∈P, z.1=x) ∨ (∃ y:ℤ, ∀ z∈P, z.2=y)

def Congruent (P T : Finset Cell) : Prop :=
  ∃ (shift : Cell) (sx sy : ℤ) (swap : Bool),
    (sx=1 ∨ sx= -1) ∧ (sy=1 ∨ sy= -1) ∧
    ∀ y : Cell, y∈T ↔ ∃ x∈P,
      let coords := if swap then (x.2,x.1) else x
      y=(shift.1+sx*coords.1,shift.2+sy*coords.2)

def PairSpan (a b : Cell) : ℤ := max |a.1-b.1| |a.2-b.2|

def CommonSpan {p : ℕ} (tiles : Fin p→Finset Cell) : Prop :=
  ∀ i j, ∀ a∈tiles i, ∀ b∈tiles i,
    ∃ c∈tiles j, ∃ d∈tiles j, PairSpan a b=PairSpan c d

def Narrow {p : ℕ} (tiles : Fin p→Finset Cell) : Prop :=
  ∀ i, ∀ a∈tiles i, ∀ b∈tiles i,
    |a.1-b.1|<(p:ℤ)-1 ∧ |a.2-b.2|<(p:ℤ)-1

theorem common_span_of_congruent {p : ℕ} (tiles : Fin p→Finset Cell)
    (hc : ∀ i j, Congruent (tiles i) (tiles j)) : CommonSpan tiles := by
  intro i j a ha b hb
  obtain ⟨shift,sx,sy,swap,hx,hy,hm⟩ := hc i j
  let f : Cell→Cell := fun x =>
    let coords := if swap then (x.2,x.1) else x
    (shift.1+sx*coords.1,shift.2+sy*coords.2)
  refine ⟨f a,(hm (f a)).mpr ⟨a,ha,rfl⟩,f b,(hm (f b)).mpr ⟨b,hb,rfl⟩,?_⟩
  have habs (c s u v : ℤ) (hs : s=1∨s= -1) :
      |(c+s*u)-(c+s*v)|=|u-v| := by
    calc
      _ = |s*(u-v)| := by congr 1; ring
      _ = _ := by
        rcases hs with h|h
        · simp [h]
        · simp [h,abs_sub_comm]
  cases swap
  · change max |a.1-b.1| |a.2-b.2| = max
      |(shift.1+sx*a.1)-(shift.1+sx*b.1)| |(shift.2+sy*a.2)-(shift.2+sy*b.2)|
    rw [habs _ _ _ _ hx,habs _ _ _ _ hy]
  · change max |a.1-b.1| |a.2-b.2| = max
      |(shift.1+sx*a.2)-(shift.1+sx*b.2)| |(shift.2+sy*a.1)-(shift.2+sy*b.1)|
    rw [habs _ _ _ _ hx,habs _ _ _ _ hy,max_comm]

theorem coord_step_le (v : Bool) (a b : Cell) (h : Adj a b) :
    axisValue v b ≤ axisValue v a+1 := by
  rcases adj_cases a b h with ⟨hx,hy⟩|⟨hy,hx⟩ <;>
    cases v <;> simp [axisValue] <;> omega

theorem projection_between {P : Finset Cell} (ht : Connected P)
    (v : Bool) (a b : Cell) (ha : a∈P) (hb : b∈P)
    (k : ℤ) (hlo : axisValue v a≤k) (hhi : k≤axisValue v b) :
    ∃ z∈P, axisValue v z=k := by
  by_contra! hn
  have ha' : axisValue v a<k := by have h := hn a ha; omega
  have hwalk := ht a ha b hb
  have hstay : ∀ w : Cell,
      Relation.ReflTransGen (fun a b : Cell => a∈P ∧ b∈P ∧ Adj a b) a w →
      axisValue v w<k := by
    intro w hw
    induction hw with
    | refl => exact ha'
    | @tail z w _ e ih =>
      have hs := coord_step_le v z w e.2.2
      have hn' := hn w e.2.1
      omega
  exact (not_lt_of_ge hhi) (hstay b hwalk)

theorem board_coord {p : ℕ} {z : Cell} (h : Board p z) (v : Bool) :
    0≤axisValue v z ∧ axisValue v z<(p:ℤ) := by
  cases v
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.2.1,h.2.2.2⟩

theorem straight_of_full_span {p : ℕ} {P : Finset Cell}
    (hcard : P.card=p) (ht : Connected P)
    (_hboard : ∀ z∈P, Board p z)
    (v : Bool) (a b : Cell) (ha : a∈P) (hb : b∈P)
    (hlo : axisValue v a=0) (hhi : axisValue v b=(p:ℤ)-1) :
    Straight P := by
  classical
  let R : Finset ℤ := (Finset.range p).image (fun n : ℕ => (n:ℤ))
  have hR : R.card=p := by
    unfold R
    rw [Finset.card_image_of_injective _]
    · simp
    · intro x y h
      change (x:ℤ)=(y:ℤ) at h
      exact_mod_cast h
  have hsub : R⊆P.image (axisValue v) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    have hnp := Finset.mem_range.mp hn
    obtain ⟨z,hz,he⟩ := projection_between ht v a b ha hb (n:ℤ)
      (by rw [hlo]; omega) (by rw [hhi]; omega)
    exact Finset.mem_image.mpr ⟨z,hz,he⟩
  have hc : (P.image (axisValue v)).card=P.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s:=P) (f:=axisValue v)
    omega
  have hinj : Set.InjOn (axisValue v) (↑P : Set Cell) := Finset.card_image_iff.mp hc
  have hstep : ∀ x∈P, ∀ y∈P, Adj x y → axisValue (!v) x=axisValue (!v) y := by
    intro x hx y hy hxy
    have h : axisValue v x=axisValue v y ∨ axisValue (!v) x=axisValue (!v) y := by
      rcases adj_cases x y hxy with ⟨h1,_⟩|⟨h2,_⟩ <;>
        cases v <;> simp [axisValue] <;> omega
    rcases h with h|h
    · rw [hinj hx hy h]
    · exact h
  have hconst : ∀ z∈P, axisValue (!v) z=axisValue (!v) a := by
    intro z hz
    have hw := ht a ha z hz
    have hstay : ∀ w : Cell,
        Relation.ReflTransGen (fun a b : Cell => a∈P ∧ b∈P ∧ Adj a b) a w →
        axisValue (!v) w=axisValue (!v) a := by
      intro w hr
      induction hr with
      | refl => rfl
      | @tail u w _ e ih =>
        exact (hstep u e.1 w e.2.1 e.2.2).symm.trans ih
    exact hstay z hw
  cases v
  · exact Or.inr ⟨a.2,by simpa [axisValue] using hconst⟩
  · exact Or.inl ⟨a.1,by simpa [axisValue] using hconst⟩

theorem coord_narrow_of_nonstraight {p : ℕ} {P : Finset Cell}
    (hcard : P.card=p) (ht : Connected P)
    (hboard : ∀ z∈P, Board p z) (hns : ¬Straight P)
    (v : Bool) (a b : Cell) (ha : a∈P) (hb : b∈P) :
    |axisValue v a-axisValue v b|<(p:ℤ)-1 := by
  by_contra! hn
  have h1 := board_coord (hboard a ha) v
  have h2 := board_coord (hboard b hb) v
  by_cases h : 0≤axisValue v a-axisValue v b
  · rw [abs_of_nonneg h] at hn
    exact hns (straight_of_full_span hcard ht hboard v b a hb ha (by omega) (by omega))
  · rw [abs_of_nonpos (by omega : axisValue v a-axisValue v b≤0)] at hn
    exact hns (straight_of_full_span hcard ht hboard v a b ha hb (by omega) (by omega))

theorem narrow_of_nonstraight {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i, Connected (tiles i))
    (hb : ∀ z, (∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∀ i, ¬Straight (tiles i)) : Narrow tiles := by
  intro i a ha b hb'
  have hboard : ∀ z∈tiles i, Board p z := fun z hz => (hb z).mp ⟨i,hz⟩
  exact ⟨coord_narrow_of_nonstraight (hcard i) (ht i) hboard (hns i) false a b ha hb',
    coord_narrow_of_nonstraight (hcard i) (ht i) hboard (hns i) true a b ha hb'⟩

/-- Derived span witnesses from actual extrema; no explicit bbox hypothesis
remains in the bottom gap/corner lemma once narrow/common span hold. -/
theorem bottom_gap_from_invariants {p : ℕ} (tiles : Fin p→Finset Cell)
    (ht : ∀ j, Connected (tiles j))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (i : Fin p) (a b : Cell) (ha : a∈tiles i) (hb' : b∈tiles i)
    (haby : b.2=0) (habx : a.1<b.1) (hside : a.2=0∨a.1=0)
    (g : ℤ) (hga : a.1≤g) (hgb : g<b.1)
    (hgB : Board p (g,0)) : (g,0)∈tiles i := by
  classical
  let X := (tiles i).image Prod.fst
  let Y := (tiles i).image Prod.snd
  have hX : X.Nonempty := ⟨a.1,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  have hY : Y.Nonempty := ⟨a.2,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  let l := X.min' hX
  let r := X.max' hX
  let t := Y.max' hY
  obtain ⟨xl,hxl,hl⟩ := Finset.mem_image.mp (Finset.min'_mem X hX)
  obtain ⟨xr,hxr,hr⟩ := Finset.mem_image.mp (Finset.max'_mem X hX)
  obtain ⟨yt,hyt,ht'⟩ := Finset.mem_image.mp (Finset.max'_mem Y hY)
  have hbox : ∀ z∈tiles i, l≤z.1 ∧ z.1≤r ∧ 0≤z.2 ∧ z.2≤t := by
    intro z hz
    have hx : z.1∈X := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hy : z.2∈Y := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    exact ⟨Finset.min'_le X _ hx,Finset.le_max' X _ hx,
      ((hb z).mp ⟨i,hz⟩).2.2.1,Finset.le_max' Y _ hy⟩
  have hbl := (hb xl).mp ⟨i,hxl⟩
  have hbr := (hb xr).mp ⟨i,hxr⟩
  unfold Board at hbl hbr
  change xl.1=l at hl
  change xr.1=r at hr
  change yt.2=t at ht'
  have hln : 0≤l := by omega
  have hrn : r<(p:ℤ) := by omega
  have hLR : r-l<(p:ℤ)-1 := by
    have h := (hn i xr hxr xl hxl).1
    change xr.1=r at hr
    change xl.1=l at hl
    rw [hr,hl] at h
    exact (le_abs_self _).trans_lt h
  have htop : t+1<(p:ℤ) := by
    have h := (hn i yt hyt b hb').2
    change yt.2=t at ht'
    rw [ht',haby,sub_zero] at h
    have hh := le_abs_self t
    omega
  have hroom : 0<l ∨ r+1<(p:ℤ) := by omega
  have hpair : ∃ u∈tiles i, ∃ v∈tiles i, max (r-l) t ≤ PairSpan u v := by
    by_cases h : r-l≤t
    · refine ⟨yt,hyt,b,hb',?_⟩
      rw [max_eq_right h]
      unfold PairSpan
      change yt.2=t at ht'
      rw [ht',haby,sub_zero]
      exact (le_abs_self _).trans (le_max_right _ _)
    · refine ⟨xr,hxr,xl,hxl,?_⟩
      rw [max_eq_left (by omega : t≤r-l)]
      unfold PairSpan
      change xr.1=r at hr
      change xl.1=l at hl
      rw [hr,hl]
      exact (le_abs_self _).trans (le_max_left _ _)
  obtain ⟨u,hu,v,hv,huv⟩ := hpair
  have hspan : ∀ j, ∃ c∈tiles j,∃ d∈tiles j,
      max (r-l) t≤|c.1-d.1| ∨ max (r-l) t≤|c.2-d.2| := by
    intro j
    obtain ⟨c,hc',d,hd',he⟩ := hc i j u hu v hv
    have h := huv
    rw [he] at h
    unfold PairSpan at h
    exact ⟨c,hc',d,hd',le_max_iff.mp h⟩
  exact no_bottom_gap_or_corner tiles i ht hd hb l r t hln hrn htop hroom
    hbox hspan a b ha hb' haby habx hside g hga hgb hgB

end GridCut


namespace GridCut

def Flip (p : ℕ) (f : Bool) (x : ℤ) : ℤ :=
  if f then (p:ℤ)-1-x else x

def BMove (p : ℕ) (swap fx fy : Bool) (z : Cell) : Cell :=
  (Flip p fx (axisValue swap z),Flip p fy (axisValue (!swap) z))

theorem abs_flip_diff (p : ℕ) (f : Bool) (x y : ℤ) :
    |Flip p f x-Flip p f y|=|x-y| := by
  cases f
  · rfl
  · change |((p:ℤ)-1-x)-((p:ℤ)-1-y)|=|x-y|
    rw [show ((p:ℤ)-1-x)-((p:ℤ)-1-y)= -(x-y) by ring,abs_neg]

theorem BMove_inj (p : ℕ) (s fx fy : Bool) :
    Function.Injective (BMove p s fx fy) := by
  intro a b h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases s <;> cases fx <;> cases fy <;>
    simp [BMove,Flip,axisValue] at hx hy <;> exact Prod.ext (by omega) (by omega)

theorem BMove_surj (p : ℕ) (s fx fy : Bool) :
    Function.Surjective (BMove p s fx fy) := by
  intro z
  refine ⟨BMove p s (if s then fy else fx) (if s then fx else fy) z,?_⟩
  cases s <;> cases fx <;> cases fy <;>
    apply Prod.ext <;> simp [BMove,Flip,axisValue]

theorem BMove_board (p : ℕ) (s fx fy : Bool) (z : Cell) :
    Board p (BMove p s fx fy z) ↔ Board p z := by
  cases s <;> cases fx <;> cases fy <;> simp [BMove,Flip,axisValue,Board] <;> omega

theorem BMove_adj (p : ℕ) (s fx fy : Bool) (a b : Cell) :
    Adj (BMove p s fx fy a) (BMove p s fx fy b) ↔ Adj a b := by
  unfold Adj BMove
  simp only [abs_flip_diff]
  cases s <;> simp [axisValue,add_comm]

theorem BMove_span (p : ℕ) (s fx fy : Bool) (a b : Cell) :
    PairSpan (BMove p s fx fy a) (BMove p s fx fy b)=PairSpan a b := by
  unfold PairSpan BMove
  simp only [abs_flip_diff]
  cases s <;> simp [axisValue,max_comm]

def Moved {p : ℕ} (tiles : Fin p→Finset Cell) (s fx fy : Bool) : Fin p→Finset Cell :=
  fun i => (tiles i).image (BMove p s fx fy)

theorem moved_connected {p : ℕ} (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i)) (s fx fy : Bool) :
    ∀ i, Connected (Moved tiles s fx fy i) := by
  intro i u hu v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  let f := BMove p s fx fy
  have hw := ht i a ha b hb
  have hmap : ∀ w : Cell,
      Relation.ReflTransGen (fun a b : Cell => a∈tiles i ∧ b∈tiles i ∧ Adj a b) a w →
      Relation.ReflTransGen (fun a b : Cell =>
        a∈Moved tiles s fx fy i ∧ b∈Moved tiles s fx fy i ∧ Adj a b) (f a) (f w) := by
    intro w hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w _ e ih =>
      exact ih.tail ⟨Finset.mem_image.mpr ⟨u,e.1,rfl⟩,
        Finset.mem_image.mpr ⟨w,e.2.1,rfl⟩,(BMove_adj p s fx fy u w).mpr e.2.2⟩
  exact hmap b hw

theorem moved_disjoint {p : ℕ} (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j)) (s fx fy : Bool) :
    ∀ i j,i≠j→Disjoint (Moved tiles s fx fy i) (Moved tiles s fx fy j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,haz⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz'
  have he := BMove_inj p s fx fy (haz.trans hbz.symm)
  exact (Finset.disjoint_left.mp (hd i j hij)) ha (he ▸ hb)

theorem moved_cover {p : ℕ} (tiles : Fin p→Finset Cell)
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z) (s fx fy : Bool) :
    ∀ z,(∃ i,z∈Moved tiles s fx fy i) ↔ Board p z := by
  intro z
  obtain ⟨x,rfl⟩ := BMove_surj p s fx fy z
  rw [BMove_board]
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hi
    have he' := BMove_inj p s fx fy he
    exact (hb x).mp ⟨i,he' ▸ hy⟩
  · intro hz
    obtain ⟨i,hi⟩ := (hb x).mpr hz
    exact ⟨i,Finset.mem_image.mpr ⟨x,hi,rfl⟩⟩

theorem moved_narrow {p : ℕ} (tiles : Fin p→Finset Cell)
    (hn : Narrow tiles) (s fx fy : Bool) : Narrow (Moved tiles s fx fy) := by
  intro i a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp hb
  have h := hn i a0 ha0 b0 hb0
  unfold BMove
  simp only [abs_flip_diff]
  cases s
  · simpa [axisValue] using h
  · simpa [axisValue] using And.intro h.2 h.1

theorem moved_common {p : ℕ} (tiles : Fin p→Finset Cell)
    (hc : CommonSpan tiles) (s fx fy : Bool) : CommonSpan (Moved tiles s fx fy) := by
  intro i j a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c,hc',d,hd',he⟩ := hc i j a0 ha0 b0 hb0
  exact ⟨BMove p s fx fy c,Finset.mem_image.mpr ⟨c,hc',rfl⟩,
    BMove p s fx fy d,Finset.mem_image.mpr ⟨d,hd',rfl⟩,by simpa only [BMove_span] using he⟩

def Level (p : ℕ) (high : Bool) : ℤ := if high then (p:ℤ)-1 else 0

theorem flip_level (p : ℕ) (h : Bool) : Flip p h (Level p h)=0 := by
  cases h <;> simp [Flip,Level]

theorem moved_mem_iff {p : ℕ} (tiles : Fin p→Finset Cell)
    (s fx fy : Bool) (i : Fin p) (z : Cell) :
    BMove p s fx fy z∈Moved tiles s fx fy i ↔ z∈tiles i := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    have he' := BMove_inj p s fx fy he
    exact he' ▸ hx
  · intro h
    exact Finset.mem_image.mpr ⟨z,h,rfl⟩

/-- Every one of the four side-contact profiles is contiguous. -/
theorem all_side_interval {p : ℕ} (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (i : Fin p) (normal high : Bool) (a b z : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (han : axisValue normal a=Level p high)
    (hbn : axisValue normal b=Level p high)
    (hzn : axisValue normal z=Level p high) (hzB : Board p z)
    (hlo : axisValue (!normal) a≤axisValue (!normal) z)
    (hhi : axisValue (!normal) z≤axisValue (!normal) b) :
    z∈tiles i := by
  by_cases he : axisValue (!normal) z=axisValue (!normal) b
  · have hzb : z=b := by
      cases normal <;> simp [axisValue] at * <;> exact Prod.ext (by omega) (by omega)
    exact hzb.symm ▸ hb'
  have hlt : axisValue (!normal) z<axisValue (!normal) b := by omega
  let s := !normal
  let f := BMove p s false high
  let tiles' := Moved tiles s false high
  have hx (w : Cell) : (f w).1=axisValue (!normal) w := by
    cases normal <;> rfl
  have hy (w : Cell) (h : axisValue normal w=Level p high) : (f w).2=0 := by
    have heq : (f w).2=Flip p high (axisValue normal w) := by cases normal <;> rfl
    rw [heq,h,flip_level]
  have ha' : f a∈tiles' i := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hb'' : f b∈tiles' i := Finset.mem_image.mpr ⟨b,hb',rfl⟩
  have hz' : f z=((f z).1,0) := Prod.ext rfl (hy z hzn)
  have hzB' : Board p ((f z).1,0) := by
    rw [← hz']
    exact (BMove_board p s false high z).mpr hzB
  have hm := bottom_gap_from_invariants tiles'
    (moved_connected tiles ht s false high) (moved_disjoint tiles hd s false high)
    (moved_cover tiles hb s false high) (moved_narrow tiles hn s false high)
    (moved_common tiles hc s false high) i (f a) (f b) ha' hb''
    (hy b hbn) (by rw [hx,hx]; omega) (Or.inl (hy a han)) ((f z).1)
    (by rw [hx,hx]; exact hlo) (by rw [hx,hx]; exact hlt) hzB'
  rw [← hz'] at hm
  exact (moved_mem_iff tiles s false high i z).mp hm

/-- Every pair of adjacent side contacts contains its physical corner. -/
theorem all_corner_contains {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (i : Fin p) (fx fy : Bool) (a b : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (hax : a.1=Level p fx) (hby : b.2=Level p fy) :
    (Level p fx,Level p fy)∈tiles i := by
  let f := BMove p false fx fy
  let tiles' := Moved tiles false fx fy
  let z : Cell := (Level p fx,Level p fy)
  have hz : f z=(0,0) := by
    apply Prod.ext <;> simp [f,z,BMove,axisValue,flip_level]
  have ha0 : (f a).1=0 := by
    change Flip p fx a.1=0
    rw [hax,flip_level]
  have hb0 : (f b).2=0 := by
    change Flip p fy b.2=0
    rw [hby,flip_level]
  have ha' : f a∈tiles' i := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hb'' : f b∈tiles' i := Finset.mem_image.mpr ⟨b,hb',rfl⟩
  by_cases hbx : (f b).1=0
  · have he : f b=(0,0) := Prod.ext hbx hb0
    have hzb : f z∈tiles' i := by rw [hz,← he]; exact hb''
    exact (moved_mem_iff tiles false fx fy i z).mp hzb
  have hB : Board p (f b) := (BMove_board p false fx fy b).mpr ((hb b).mp ⟨i,hb'⟩)
  have hm := bottom_gap_from_invariants tiles'
    (moved_connected tiles ht false fx fy) (moved_disjoint tiles hd false fx fy)
    (moved_cover tiles hb false fx fy) (moved_narrow tiles hn false fx fy)
    (moved_common tiles hc false fx fy) i (f a) (f b) ha' hb''
    hb0 (by rw [ha0]; have h := hB.1; omega) (Or.inr ha0) 0
    (by rw [ha0]) (by have h := hB.1; omega) (by unfold Board; dsimp; omega)
  rw [← hz] at hm
  exact (moved_mem_iff tiles false fx fy i z).mp hm

end GridCut


namespace GridCut

theorem straight_of_congruent {P T : Finset Cell} (hc : Congruent P T)
    (hP : Straight P) : Straight T := by
  obtain ⟨shift,sx,sy,swap,_,_,hm⟩ := hc
  rcases hP with ⟨c,hc⟩|⟨c,hc⟩
  · cases swap
    · refine Or.inl ⟨shift.1+sx*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]
    · refine Or.inr ⟨shift.2+sy*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]
  · cases swap
    · refine Or.inr ⟨shift.2+sy*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]
    · refine Or.inl ⟨shift.1+sx*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]

theorem nonstraight_all {p : ℕ} (tiles : Fin p→Finset Cell)
    (hc : ∀ i j,Congruent (tiles i) (tiles j))
    (hex : ∃ i,¬Straight (tiles i)) : ∀ j,¬Straight (tiles j) := by
  obtain ⟨i,hi⟩ := hex
  intro j hj
  exact hi (straight_of_congruent (hc j i) hj)

/-- The four-side interval property follows directly from original
prime-square assumptions on any hypothetical nonstraight tiling. -/
theorem all_side_interval_of_congruent {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i))
    (i : Fin p) (normal high : Bool) (a b z : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (han : axisValue normal a=Level p high)
    (hbn : axisValue normal b=Level p high)
    (hzn : axisValue normal z=Level p high) (hzB : Board p z)
    (hlo : axisValue (!normal) a≤axisValue (!normal) z)
    (hhi : axisValue (!normal) z≤axisValue (!normal) b) :
    z∈tiles i :=
  all_side_interval tiles ht hd hb
    (narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns))
    (common_span_of_congruent tiles hcong) i normal high a b z ha hb' han hbn hzn hzB hlo hhi

/-- The adjacent-side corner property follows from actual tiling,
cardinality and congruence alone in the nonstraight case. -/
theorem all_corner_contains_of_congruent {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i))
    (i : Fin p) (fx fy : Bool) (a b : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (hax : a.1=Level p fx) (hby : b.2=Level p fy) :
    (Level p fx,Level p fy)∈tiles i :=
  all_corner_contains hp tiles ht hd hb
    (narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns))
    (common_span_of_congruent tiles hcong) i fx fy a b ha hb' hax hby

end GridCut


namespace GridCut

def Face (P : Finset Cell) (normal : Bool) (c : ℤ) : Finset Cell :=
  P.filter (fun z => axisValue normal z=c)

def LineContiguous (P : Finset Cell) (normal : Bool) (c : ℤ) : Prop :=
  ∀ a∈P, ∀ b∈P, axisValue normal a=c → axisValue normal b=c →
    ∀ z, axisValue normal z=c → axisValue (!normal) a≤axisValue (!normal) z →
      axisValue (!normal) z≤axisValue (!normal) b → z∈P

/-- Any bottom wall contact transports to a contiguous extreme face of the
prototype with exactly the same number of cells. -/
theorem bottom_face_correspondence {p : ℕ} (P T : Finset Cell)
    (hc : Congruent P T) (hboard : ∀ z∈T,Board p z)
    (hcont : LineContiguous T true 0) :
    ∃ v : Bool, ∃ c : ℤ,
      ((∀ x∈P,c≤axisValue v x)∨(∀ x∈P,axisValue v x≤c)) ∧
      (Face P v c).card=(Face T true 0).card ∧
      LineContiguous P v c := by
  classical
  obtain ⟨shift,sx,sy,swap,hx,hy,hm⟩ := hc
  let f : Cell→Cell := fun x =>
    let coords := if swap then (x.2,x.1) else x
    (shift.1+sx*coords.1,shift.2+sy*coords.2)
  let v := !swap
  let c := -sy*shift.2
  have hf : Function.Injective f := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> cases swap <;>
      simp [f,hx,hy] at h1 h2 <;> exact Prod.ext (by omega) (by omega)
  have hxf (z : Cell) : (f z).1=shift.1+sx*axisValue (!v) z := by
    cases swap <;> rfl
  have hyf (z : Cell) : (f z).2=shift.2+sy*axisValue v z := by
    cases swap <;> rfl
  have him (z : Cell) (hz : z∈P) : f z∈T :=
    (hm (f z)).mpr ⟨z,hz,rfl⟩
  have hiff (z : Cell) : (f z).2=0 ↔ axisValue v z=c := by
    rw [hyf]
    rcases hy with hy|hy <;> simp [c,hy] <;> omega
  have hext : (∀ x∈P,c≤axisValue v x)∨(∀ x∈P,axisValue v x≤c) := by
    rcases hy with h|h
    · left
      intro z hz
      have hB := (hboard (f z) (him z hz)).2.2.1
      rw [hyf,h] at hB
      simp [c,h] at *
      omega
    · right
      intro z hz
      have hB := (hboard (f z) (him z hz)).2.2.1
      rw [hyf,h] at hB
      simp [c,h] at *
      omega
  have heq : (Face P v c).image f = Face T true 0 := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hz
      have h := Finset.mem_filter.mp hx'
      exact Finset.mem_filter.mpr ⟨him x h.1,(hiff x).mpr h.2⟩
    · intro hz
      have h := Finset.mem_filter.mp hz
      obtain ⟨x,hx',he⟩ := (hm z).mp h.1
      have h' : z=f x := he
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hx',(hiff x).mp (h' ▸ h.2)⟩,h'.symm⟩
  refine ⟨v,c,hext,?_,?_⟩
  · rw [← heq,Finset.card_image_of_injective _ hf]
  · intro a ha b hb han hbn z hzn hlo hhi
    have ha' := him a ha
    have hb' := him b hb
    have han' := (hiff a).mpr han
    have hbn' := (hiff b).mpr hbn
    have hzn' := (hiff z).mpr hzn
    have ht : f z∈T := by
      rcases hx with hx|hx
      · apply hcont (f a) ha' (f b) hb' han' hbn' (f z) hzn'
        · change (f a).1≤(f z).1
          rw [hxf,hxf,hx]
          omega
        · change (f z).1≤(f b).1
          rw [hxf,hxf,hx]
          omega
      · apply hcont (f b) hb' (f a) ha' hbn' han' (f z) hzn'
        · change (f b).1≤(f z).1
          rw [hxf,hxf,hx]
          omega
        · change (f z).1≤(f a).1
          rw [hxf,hxf,hx]
          omega
    obtain ⟨w,hw,he⟩ := (hm (f z)).mp ht
    have he' : f z=f w := he
    exact (hf he').symm ▸ hw

theorem bottom_contiguous_of_congruent {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) :
    LineContiguous (tiles i) true 0 := by
  intro a ha b hb' han hbn z hzn hlo hhi
  have hBa := (hb a).mp ⟨i,ha⟩
  have hBb := (hb b).mp ⟨i,hb'⟩
  have hBz : Board p z := by
    change z.2=0 at hzn
    change a.1≤z.1 at hlo
    change z.1≤b.1 at hhi
    unfold Board at *
    omega
  exact all_side_interval_of_congruent tiles hcard ht hcong hd hb hns i true false
    a b z ha hb' han hbn hzn hBz hlo hhi

theorem prototype_bottom_face {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i j : Fin p) :
    ∃ v : Bool, ∃ c : ℤ,
      ((∀ x∈tiles j,c≤axisValue v x)∨(∀ x∈tiles j,axisValue v x≤c)) ∧
      (Face (tiles j) v c).card=(Face (tiles i) true 0).card ∧
      LineContiguous (tiles j) v c :=
  bottom_face_correspondence (tiles j) (tiles i) (hcong j i)
    (fun z hz => (hb z).mp ⟨i,hz⟩) (bottom_contiguous_of_congruent tiles hcard ht hcong hd hb hns i)

end GridCut


open scoped BigOperators
namespace GridCut

/-- Bottom contacts partition the p bottom-wall cells exactly. -/
theorem bottom_face_sum {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z) :
    ∑ i : Fin p, (Face (tiles i) true 0).card = p := by
  classical
  let f : Fin p→Cell := fun x => ((x.val:ℤ),0)
  let B : Finset Cell := Finset.univ.image f
  let R : Fin p→Finset Cell := fun i => Face (tiles i) true 0
  have hfi : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg Prod.fst hab
    change (a.val:ℤ)=(b.val:ℤ) at h
    exact_mod_cast h
  have hBc : B.card=p := by
    change (Finset.univ.image f).card=p
    rw [Finset.card_image_of_injective _ hfi]
    simp
  have hBd : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint R := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.disjoint_left.mp (hd i j hij))
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1
  have hU : (Finset.univ : Finset (Fin p)).biUnion R=B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
      have hm : z∈tiles i ∧ z.2=0 := Finset.mem_filter.mp hi
      have hB := (hb z).mp ⟨i,hm.1⟩
      have hidx : z.1.toNat<p := by unfold Board at hB; omega
      apply Finset.mem_image.mpr
      refine ⟨⟨z.1.toNat,hidx⟩,Finset.mem_univ _,?_⟩
      apply Prod.ext
      · change (z.1.toNat:ℤ)=z.1
        unfold Board at hB
        omega
      · exact hm.2.symm
    · intro hz
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
      have hboard : Board p (f x) := by
        dsimp [Board,f]
        have hxl := x.isLt
        omega
      obtain ⟨i,hi⟩ := (hb (f x)).mpr hboard
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [← hx]
      exact Finset.mem_filter.mpr ⟨hi,rfl⟩
  calc
    (∑ i : Fin p, (Face (tiles i) true 0).card) =
      ((Finset.univ : Finset (Fin p)).biUnion R).card :=
        (Finset.card_biUnion hBd).symm
    _=p := by rw [hU,hBc]

theorem sum_mod_two_zero {α : Type*} [DecidableEq α] (S : Finset α) (f : α→ℕ)
    (h : ∀ i∈S,(f i)%2=0) : (∑ i∈S,f i)%2=0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

/-- Every prototype of a nonstraight congruent tiling of an odd square
has a nonempty odd-cardinality contiguous extreme face. -/
theorem odd_contiguous_extreme_face {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (j : Fin p) :
    ∃ v : Bool, ∃ c : ℤ,
      ((∀ x∈tiles j,c≤axisValue v x)∨(∀ x∈tiles j,axisValue v x≤c)) ∧
      (Face (tiles j) v c).card%2=1 ∧ LineContiguous (tiles j) v c := by
  have hi : ∃ i : Fin p, (Face (tiles i) true 0).card%2=1 := by
    by_contra! hn
    have hmod := sum_mod_two_zero (Finset.univ : Finset (Fin p))
      (fun i => (Face (tiles i) true 0).card) (by intro i _; have h := hn i; omega)
    rw [bottom_face_sum hp tiles hd hb,ho] at hmod
    omega
  obtain ⟨i,hi⟩ := hi
  obtain ⟨v,c,he,hc,hcont⟩ := prototype_bottom_face tiles hcard ht hcong hd hb hns i j
  exact ⟨v,c,he,by rw [hc]; exact hi,hcont⟩

end GridCut


-- Complete GridCut topology, all walls, exact extreme face transport, and
-- odd contiguous extreme face necessity. Strict pinned Lean4.33.1 direct
-- stdin exit0; standard axioms only.


namespace PrimeCheckerboardMembership

def chi (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

def scoreCell (z : ℤ × ℤ) : ℤ :=
  chi z.1 + chi z.2 + chi z.1 * chi z.2

def scoreTile (S : Finset (ℤ × ℤ)) : ℤ := ∑ z ∈ S, scoreCell z

theorem chi_range (p : ℕ) :
    ∑ a ∈ Finset.range p, chi (a:ℤ) = (p%2:ℕ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    unfold chi
    split_ifs <;> omega

def toCell (ab : ℕ × ℕ) : ℤ × ℤ := ((ab.1:ℤ),(ab.2:ℤ))

theorem toCellInj : Function.Injective toCell := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (a.1:ℤ)=(b.1:ℤ) at hx
    exact_mod_cast hx
  · have hy := congrArg Prod.snd h
    change (a.2:ℤ)=(b.2:ℤ) at hy
    exact_mod_cast hy

def board (p : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range p).product (Finset.range p)).image toCell

theorem board_mem (p : ℕ) (z : ℤ × ℤ) :
    z ∈ board p ↔ 0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ) := by
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
    rw [Finset.mem_range] at h1 h2
    dsimp [toCell]
    omega
  · intro hz
    apply Finset.mem_image.mpr
    refine ⟨(z.1.toNat,z.2.toNat), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_range.mpr <;> omega
    · apply Prod.ext <;> dsimp [toCell] <;> omega

theorem board_score (p : ℕ) (hp : p%2=1) :
    scoreTile (board p) = 2*(p:ℤ)+1 := by
  classical
  have hχ : ∑ a ∈ Finset.range p, chi (a:ℤ) = 1 := by
    rw [chi_range, hp]
    norm_num
  unfold scoreTile board
  rw [Finset.sum_image (fun x _ y _ h => toCellInj h)]
  change (∑ x ∈ (Finset.range p) ×ˢ (Finset.range p), scoreCell (toCell x)) = _
  rw [Finset.sum_product]
  simp only [scoreCell, toCell, Finset.sum_add_distrib]
  have hm : (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
      chi (x:ℤ) * chi (y:ℤ)) = 1 := by
    simp_rw [← Finset.mul_sum, hχ, mul_one]
    exact hχ
  rw [hm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hχ, mul_one]
  rw [← Finset.mul_sum, hχ]
  omega

theorem score_sum_of_tiling
    {p : ℕ} (hp : p%2=1)
    (tiles : Fin p → Finset (ℤ × ℤ))
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ × ℤ, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ)) :
    ∑ i : Fin p, scoreTile (tiles i) = 2*(p:ℤ)+1 := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint tiles := by
    intro i _ j _ hij
    exact hd i j hij
  have hu : (Finset.univ : Finset (Fin p)).biUnion tiles = board p := by
    ext z
    rw [board_mem, ← hb]
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
      exact ⟨i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩ := hz
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  unfold scoreTile
  rw [← Finset.sum_biUnion hdisj, hu]
  exact board_score p hp

end PrimeCheckerboardMembership


namespace PrimeCheckerboardMembership

theorem chi_cases (x : ℤ) : chi x = 1 ∨ chi x = -1 := by
  unfold chi
  split_ifs <;> simp

theorem chi_add (x y : ℤ) : chi (x+y) = chi x * chi y := by
  unfold chi
  split_ifs <;> norm_num at * <;> omega

theorem chi_neg (x : ℤ) : chi (-x) = chi x := by
  unfold chi
  split_ifs <;> omega

theorem chi_sign (s x : ℤ) (hs : s=1 ∨ s= -1) : chi (s*x) = chi x := by
  rcases hs with h|h
  · simp [h]
  · simp [h, chi_neg]

def axX (P : Finset (ℤ×ℤ)) : ℤ := ∑ z∈P, chi z.1
def axY (P : Finset (ℤ×ℤ)) : ℤ := ∑ z∈P, chi z.2
def axXY (P : Finset (ℤ×ℤ)) : ℤ := ∑ z∈P, chi z.1 * chi z.2

def move (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool) (z : ℤ×ℤ) : ℤ×ℤ :=
  (shift.1 + sx * (if swap then z.2 else z.1),
    shift.2 + sy * (if swap then z.1 else z.2))

theorem move_injective (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1) :
    Function.Injective (move shift sx sy swap) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    cases swap <;> simp [move,hx,hy] at h1 h2 <;>
      exact Prod.ext (by omega) (by omega)

theorem score_move
    (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P, z=move shift sx sy swap x) :
    scoreTile T =
      chi (if swap then shift.2 else shift.1) * axX P +
      chi (if swap then shift.1 else shift.2) * axY P +
      chi shift.1 * chi shift.2 * axXY P := by
  classical
  have hI : P.image (move shift sx sy swap) = T := by
    ext z
    rw [hm]
    constructor
    · intro hz
      obtain ⟨x,hx',h⟩ := Finset.mem_image.mp hz
      exact ⟨x,hx',h.symm⟩
    · intro hz
      obtain ⟨x,hx',h⟩ := hz
      exact Finset.mem_image.mpr ⟨x,hx',h.symm⟩
  unfold scoreTile
  rw [← hI, Finset.sum_image (fun x _ y _ h => move_injective shift sx sy swap hx hy h)]
  cases swap <;> simp only [scoreCell, move, Bool.false_eq_true, if_false,
    if_true, chi_add, chi_sign sx _ hx, chi_sign sy _ hy, axX,axY,axXY]
  all_goals
    simp only [Finset.sum_add_distrib]
  · have hprod : (∑ z∈P, (chi shift.1 * chi z.1) * (chi shift.2 * chi z.2)) =
        chi shift.1 * chi shift.2 * (∑ z∈P, chi z.1 * chi z.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hprod, ← Finset.mul_sum, ← Finset.mul_sum]
  · have hprod : (∑ z∈P, (chi shift.1 * chi z.2) * (chi shift.2 * chi z.1)) =
        chi shift.1 * chi shift.2 * (∑ z∈P, chi z.1 * chi z.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hprod, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

theorem score_family_move
    (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P, z=move shift sx sy swap x)
    (hX : axX P = -1) (hY : axY P = -3) (hZ : axXY P = -1) :
    scoreTile T ≤ 3 := by
  rw [score_move P T shift sx sy swap hx hy hm,hX,hY,hZ]
  rcases chi_cases shift.1 with h1|h1 <;> rcases chi_cases shift.2 with h2|h2 <;>
    cases swap <;> norm_num [h1,h2]

theorem score_family_bottom_move
    (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P, z=move shift sx sy swap x)
    (hX : axX P = -1) (hY : axY P = -3) (hZ : axXY P = -1)
    (hn : (if swap then shift.1 else shift.2)%2=0) :
    scoreTile T ≤ -1 := by
  rw [score_move P T shift sx sy swap hx hy hm,hX,hY,hZ]
  cases swap
  · simp at hn
    have h2 : chi shift.2=1 := by simp [chi,hn]
    rcases chi_cases shift.1 with h1|h1 <;> norm_num [h1,h2]
  · simp at hn
    have h1 : chi shift.1=1 := by simp [chi,hn]
    rcases chi_cases shift.2 with h2|h2 <;> norm_num [h1,h2]

end PrimeCheckerboardMembership

namespace PrimeBoundaryCheckerboard

/-- Exact numerical core: at least p-4 of the p tiles have score at most -1,
all tiles at most 3, but their total is 2p+1. -/
theorem score_obstruction
    {p : ℕ} (hp : 6 ≤ p)
    (good : Finset (Fin p)) (score : Fin p → ℤ)
    (hperim : 4*(p:ℤ) ≤ 4*(good.card:ℤ) +
      2*((p:ℤ)+4-(good.card:ℤ)))
    (hgood : ∀ i ∈ good, score i ≤ -1)
    (hall : ∀ i, score i ≤ 3)
    (hsum : ∑ i : Fin p, score i = 2*(p:ℤ)+1) : False := by
  classical
  let ind : Fin p → ℤ := fun i => if i ∈ good then 1 else 0
  have hi : (∑ i : Fin p, ind i) = (good.card:ℤ) := by
    have hf : (Finset.univ : Finset (Fin p)).filter (fun i => i ∈ good) = good := by
      ext i
      simp
    change (∑ i : Fin p, if i ∈ good then (1:ℤ) else 0) = _
    rw [← Finset.sum_filter, hf]
    simp
  have hle : (∑ i : Fin p, score i) ≤ ∑ i : Fin p, (3-4*ind i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ∈ good
    · simpa [ind, h] using hgood i h
    · simpa [ind, h] using hall i
  have heq : (∑ i : Fin p, (3-4*ind i)) = 3*(p:ℤ)-4*(good.card:ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hi]
    simp [mul_comm]
  rw [heq, hsum] at hle
  omega

/-- Per-tile contact bridge, based only on count of its occupied sides and
length sum over these sides. Every length-four tile has at most one such
side; any other contact length is at most two. -/
theorem score_obstruction_from_counts
    {p : ℕ} (hp : 6 ≤ p)
    (good : Finset (Fin p)) (score : Fin p → ℤ)
    (touch len : Fin p → ℕ)
    (hperim : ∑ i : Fin p, len i = 4*p)
    (htouch : ∑ i : Fin p, touch i ≤ p+4)
    (hlen : ∀ i : Fin p, (len i:ℤ) ≤ 2*(touch i:ℤ)+
      2*(if i∈good then (1:ℤ) else 0))
    (hgood : ∀ i∈good, score i ≤ -1)
    (hall : ∀ i, score i ≤ 3)
    (hsum : ∑ i : Fin p, score i = 2*(p:ℤ)+1) : False := by
  classical
  have hi : (∑ i : Fin p, if i ∈ good then (1:ℤ) else 0) =
      (good.card:ℤ) := by
    have hf : (Finset.univ : Finset (Fin p)).filter (fun i => i ∈ good) = good := by
      ext i
      simp
    rw [← Finset.sum_filter, hf]
    simp
  have hsumlen : (∑ i : Fin p, (len i:ℤ)) ≤
      ∑ i : Fin p, (2*(touch i:ℤ)+2*(if i∈good then (1:ℤ) else 0)) :=
    Finset.sum_le_sum (fun i _ => hlen i)
  have hL : (∑ i : Fin p, (len i:ℤ)) = 4*(p:ℤ) := by
    exact_mod_cast hperim
  have hT : (∑ i : Fin p, (touch i:ℤ)) ≤ (p:ℤ)+4 := by
    exact_mod_cast htouch
  rw [hL, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hi] at hsumlen
  apply score_obstruction hp good score _ hgood hall hsum
  omega

/-- Local phase calculation for any D4 placement of the explicit prototype.
The local y phase is +1 whenever the unique length-four face is exposed. -/
theorem phase_bound (sx sy : ℤ)
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) :
    -sx - 3*sy - sx*sy ≤ 3 := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

theorem phase_good (sx : ℤ) (hx : sx = 1 ∨ sx = -1) :
    -sx - 3*1 - sx*1 ≤ -1 := by
  rcases hx with hx|hx <;> simp [hx]

end PrimeBoundaryCheckerboard


namespace PrimeBoundaryCheckerboard

/-- Exact contact count for any finite board side set, via disjoint coverage. -/
theorem wall_card_partition {α : Type*} [DecidableEq α] {p : ℕ}
    (tiles : Fin p → Finset α) (W : Finset α)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hc : ∀ z∈W, ∃ i, z∈tiles i) :
    ∑ i : Fin p, (tiles i ∩ W).card = W.card := by
  classical
  let R : Fin p → Finset α := fun i => tiles i ∩ W
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint R := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact (Finset.disjoint_left.mp (hd i j hij))
      (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1
  have hu : (Finset.univ : Finset (Fin p)).biUnion R = W := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_inter.mp hi).2
    · intro hz
      obtain ⟨i,hi⟩ := hc z hz
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hi,hz⟩⟩
  calc
    _ = ((Finset.univ : Finset (Fin p)).biUnion R).card :=
      (Finset.card_biUnion hdisj).symm
    _ = _ := congrArg Finset.card hu

theorem four_wall_perimeter {α : Type*} [DecidableEq α] {p : ℕ}
    (tiles : Fin p → Finset α) (walls : Fin 4 → Finset α)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hc : ∀ s z, z∈walls s → ∃ i, z∈tiles i)
    (hw : ∀ s, (walls s).card = p) :
    ∑ i : Fin p, ∑ s : Fin 4, (tiles i ∩ walls s).card = 4*p := by
  rw [Finset.sum_comm]
  simp_rw [wall_card_partition tiles _ hd (hc _), hw]
  simp

def touchCount (len : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun s => 0 < len s)).card

def longCount (len : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun s => len s = 4)).card

theorem indicator_count {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ i : α, if P i then (1:ℕ) else 0) =
      (Finset.univ.filter P).card := by
  rw [← Finset.sum_filter]
  simp

theorem local_contact_budget (len : Fin 4 → ℕ)
    (h : ∀ s, len s ≤ 2 ∨ len s = 4) :
    ∑ s : Fin 4, len s ≤ 2*touchCount len + 2*longCount len := by
  have hs : ∀ s : Fin 4, len s ≤
      2*(if 0 < len s then 1 else 0) + 2*(if len s=4 then 1 else 0) := by
    intro s
    rcases h s with h|h <;> split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun s _ => hs s)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, indicator_count,
    touchCount, longCount] using ht

/-- Finite contact bookkeeping and parity score completely combined.
Geometric content remains in the four incidence hypotheses. -/
theorem four_side_score_obstruction {p : ℕ} (hp : 6 ≤ p)
    (len : Fin p → Fin 4 → ℕ) (score : Fin p → ℤ)
    (hperim : ∑ i : Fin p, ∑ s : Fin 4, len i s = 4*p)
    (hprofile : ∀ i s, len i s ≤ 2 ∨ len i s = 4)
    (hlong : ∀ i, longCount (len i) ≤ 1)
    (htouch : ∀ i, touchCount (len i) ≤ 2)
    (hcorner : ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (len i)=2)).card ≤ 4)
    (hgood : ∀ i, longCount (len i)=1 → score i ≤ -1)
    (hall : ∀ i, score i ≤ 3)
    (hsum : ∑ i : Fin p, score i = 2*(p:ℤ)+1) : False := by
  classical
  let good : Finset (Fin p) := Finset.univ.filter (fun i => longCount (len i)=1)
  have hg : ∀ i, (if i ∈ good then (1:ℕ) else 0) = longCount (len i) := by
    intro i
    have hm := hlong i
    by_cases h : longCount (len i)=1
    · simp [good,h]
    · simp [good,h]
      omega
  have ht : (∑ i : Fin p, touchCount (len i)) ≤ p+4 := by
    have hpoint : ∀ i : Fin p, touchCount (len i) ≤
        1+(if touchCount (len i)=2 then (1:ℕ) else 0) := by
      intro i
      have hb := htouch i
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, indicator_count] at hsum
    norm_num at hsum
    omega
  apply score_obstruction_from_counts hp good score (fun i => touchCount (len i))
    (fun i => ∑ s : Fin 4, len i s) hperim ht _ _ hall hsum
  · intro i
    have h := local_contact_budget (len i) (hprofile i)
    rw [← hg i] at h
    exact_mod_cast h
  · intro i hi
    exact hgood i (Finset.mem_filter.mp hi).2

end PrimeBoundaryCheckerboard


namespace PrimeBoundaryCheckerboard
open PrimeCheckerboardMembership (scoreTile)

def wallPoint (p : ℕ) (s : Fin 4) (x : Fin p) : ℤ×ℤ :=
  if s.val=0 then ((x.val:ℤ),0)
  else if s.val=1 then ((x.val:ℤ),(p:ℤ)-1)
  else if s.val=2 then (0,(x.val:ℤ))
  else ((p:ℤ)-1,(x.val:ℤ))

def wall (p : ℕ) (s : Fin 4) : Finset (ℤ×ℤ) :=
  Finset.univ.image (wallPoint p s)

theorem wallPoint_inj (p : ℕ) (s : Fin 4) : Function.Injective (wallPoint p s) := by
  intro a b h
  apply Fin.ext
  unfold wallPoint at h
  split_ifs at h <;> simp_all

theorem wall_card (p : ℕ) (s : Fin 4) : (wall p s).card=p := by
  unfold wall
  rw [Finset.card_image_of_injective _ (wallPoint_inj p s)]
  simp

theorem wall_inside (p : ℕ) (hp : 0<p) (s : Fin 4) (z : ℤ×ℤ)
    (hz : z∈wall p s) :
    0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  have hx := x.isLt
  unfold wallPoint
  split_ifs <;> dsimp <;> omega

def wallLen {p : ℕ} (tiles : Fin p → Finset (ℤ×ℤ)) (i : Fin p) (s : Fin 4) : ℕ :=
  (tiles i ∩ wall p s).card

/-- Fully concrete board-level exclusion, with only local geometric
incidence and phase-score premises. Compatible with OMA's Cell and
coverage/disjointness statements. -/
theorem board_score_obstruction {p : ℕ} (hp : 6≤p) (ho : p%2=1)
    (tiles : Fin p → Finset (ℤ×ℤ))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ×ℤ, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hprofile : ∀ i s, wallLen tiles i s≤2 ∨ wallLen tiles i s=4)
    (hlong : ∀ i, longCount (wallLen tiles i)≤1)
    (htouch : ∀ i, touchCount (wallLen tiles i)≤2)
    (hcorner : ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (wallLen tiles i)=2)).card≤4)
    (hgood : ∀ i, longCount (wallLen tiles i)=1 → scoreTile (tiles i)≤ -1)
    (hall : ∀ i, scoreTile (tiles i)≤3) : False := by
  apply four_side_score_obstruction hp (wallLen tiles) (fun i => scoreTile (tiles i))
    _ hprofile hlong htouch hcorner hgood hall _
  · exact four_wall_perimeter tiles (wall p) hd
      (fun s z hz => (hb z).mpr (wall_inside p (by omega) s z hz)) (wall_card p)
  · exact PrimeCheckerboardMembership.score_sum_of_tiling ho tiles hd hb

end PrimeBoundaryCheckerboard


-- Combined actual board, wall, count, D4 transport and score obstruction
-- verified 2026-12-24 05:15 UTC under pinned Lean4.33.1, Mathlib,
-- -DwarningAsError=true, direct stdin exit 0; standard axioms only.


-- Append after verified GridCut four-wall transport and verified
-- PrimeBoundaryCheckerboard.board_score_obstruction source.
namespace GridCut
open PrimeBoundaryCheckerboard (wall wallPoint wall_inside wallLen touchCount)

def sideIndex (normal high : Bool) : Fin 4 :=
  if normal then (if high then 1 else 0) else (if high then 3 else 2)

theorem wallPoint_normal (p : ℕ) (normal high : Bool) (x : Fin p) :
    axisValue normal (wallPoint p (sideIndex normal high) x)=Level p high := by
  cases normal <;> cases high <;> rfl

theorem wallPoint_tangent (p : ℕ) (normal high : Bool) (x : Fin p) :
    axisValue (!normal) (wallPoint p (sideIndex normal high) x)=(x.val:ℤ) := by
  cases normal <;> cases high <;> rfl

theorem wall_member_iff (p : ℕ) (hp : 0<p) (normal high : Bool) (z : Cell) :
    z∈wall p (sideIndex normal high) ↔
      Board p z ∧ axisValue normal z=Level p high := by
  constructor
  · intro hz
    have hB := wall_inside p hp (sideIndex normal high) z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hB,wallPoint_normal p normal high x⟩
  · intro hz
    have hk := board_coord hz.1 (!normal)
    let x : Fin p := ⟨(axisValue (!normal) z).toNat,by omega⟩
    have ht : (x.val:ℤ)=axisValue (!normal) z := by dsimp [x]; omega
    have hn := wallPoint_normal p normal high x
    have ht' := wallPoint_tangent p normal high x
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_univ _,?_⟩
    have he : axisValue normal (wallPoint p (sideIndex normal high) x)=axisValue normal z :=
      hn.trans hz.2.symm
    have he' : axisValue (!normal) (wallPoint p (sideIndex normal high) x)=axisValue (!normal) z :=
      ht'.trans ht
    cases normal
    · exact Prod.ext he he'
    · exact Prod.ext he' he

def touchSet {p : ℕ} (tiles : Fin p→Finset Cell) (i : Fin p) : Finset (Fin 4) :=
  Finset.univ.filter (fun s => 0<wallLen tiles i s)

theorem touch_iff {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (i : Fin p) (normal high : Bool) :
    sideIndex normal high∈touchSet tiles i ↔
      ∃ z∈tiles i, axisValue normal z=Level p high := by
  constructor
  · intro h
    have hn : 0<(tiles i∩wall p (sideIndex normal high)).card :=
      (Finset.mem_filter.mp h).2
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hn
    have h1 := (Finset.mem_inter.mp hz).1
    have h2 := (Finset.mem_inter.mp hz).2
    exact ⟨z,h1,(wall_member_iff p hp normal high z).mp h2 |>.2⟩
  · intro h
    obtain ⟨z,hz,hn⟩ := h
    have hB := (hb z).mp ⟨i,hz⟩
    have hw := (wall_member_iff p hp normal high z).mpr ⟨hB,hn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr ⟨hz,hw⟩⟩⟩

theorem no_opposite_contacts {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (hn : Narrow tiles) (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (i : Fin p) (normal : Bool) :
    ¬(sideIndex normal false∈touchSet tiles i ∧
      sideIndex normal true∈touchSet tiles i) := by
  intro h
  obtain ⟨a,ha,ha'⟩ := (touch_iff hp tiles hb i normal false).mp h.1
  obtain ⟨b,hb',hb''⟩ := (touch_iff hp tiles hb i normal true).mp h.2
  have hspan := hn i b hb' a ha
  cases normal
  · change a.1=0 at ha'
    change b.1=(p:ℤ)-1 at hb''
    have he := hspan.1
    rw [hb'',ha',sub_zero,abs_of_nonneg (by omega)] at he
    omega
  · change a.2=0 at ha'
    change b.2=(p:ℤ)-1 at hb''
    have he := hspan.2
    rw [hb'',ha',sub_zero,abs_of_nonneg (by omega)] at he
    omega

theorem four_side_count :
    ∀ S : Finset (Fin 4),
      ¬(sideIndex false false∈S ∧ sideIndex false true∈S) →
      ¬(sideIndex true false∈S ∧ sideIndex true true∈S) →
      S.card≤2 ∧ (S.card=2→∃ fx fy : Bool,
        sideIndex false fx∈S ∧ sideIndex true fy∈S) := by
  intro S h23 h01
  change ¬((2:Fin 4)∈S ∧ (3:Fin 4)∈S) at h23
  change ¬((0:Fin 4)∈S ∧ (1:Fin 4)∈S) at h01
  have hU : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have hf : Finset.univ.filter (fun i : Fin 4 => i∈S) = S := by ext i; simp
  have hsum := (PrimeBoundaryCheckerboard.indicator_count (fun i : Fin 4 => i∈S)).symm
  rw [hf, hU] at hsum
  have h0n : (0:Fin 4)∉({1,2,3}:Finset (Fin 4)) := by decide
  have h1n : (1:Fin 4)∉({2,3}:Finset (Fin 4)) := by decide
  have h2n : (2:Fin 4)∉({3}:Finset (Fin 4)) := by decide
  simp only [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n,
    Finset.sum_singleton] at hsum
  by_cases h0 : (0:Fin 4)∈S <;> by_cases h1 : (1:Fin 4)∈S <;>
    by_cases h2 : (2:Fin 4)∈S <;> by_cases h3 : (3:Fin 4)∈S <;>
    simp_all [sideIndex, Bool.exists_bool]

/-- Fully automatic incidence hypotheses for nonbar congruent tilings,
from the discrete quadrant-cut theorem. -/
theorem automatic_incidence {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles) :
    (∀ i,touchCount (wallLen tiles i)≤2) ∧
    ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (wallLen tiles i)=2)).card≤4 := by
  classical
  have hs (i : Fin p) := four_side_count (touchSet tiles i)
    (no_opposite_contacts hp tiles hn hb i false)
    (no_opposite_contacts hp tiles hn hb i true)
  refine ⟨fun i => (hs i).1,?_⟩
  let D : Finset (Fin p) := Finset.univ.filter (fun i => touchCount (wallLen tiles i)=2)
  have hw : ∀ i∈D, ∃ c : Bool×Bool, (Level p c.1,Level p c.2)∈tiles i := by
    intro i hi
    have hcount : (touchSet tiles i).card=2 := (Finset.mem_filter.mp hi).2
    obtain ⟨fx,fy,hx,hy⟩ := (hs i).2 hcount
    obtain ⟨a,ha,ha'⟩ := (touch_iff hp tiles hb i false fx).mp hx
    obtain ⟨b,hb',hb''⟩ := (touch_iff hp tiles hb i true fy).mp hy
    exact ⟨(fx,fy),all_corner_contains hp tiles ht hd hb hn hc i fx fy a b ha hb' ha' hb''⟩
  let f : ↥D→Bool×Bool := fun x => Classical.choose (hw x.val x.property)
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_contra hn'
    have ha : (Level p (f a).1,Level p (f a).2)∈tiles a.val :=
      Classical.choose_spec (hw a.val a.property)
    have hb' : (Level p (f b).1,Level p (f b).2)∈tiles b.val :=
      Classical.choose_spec (hw b.val b.property)
    rw [he] at ha
    exact (Finset.disjoint_left.mp (hd a.val b.val hn')) ha hb'
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe] at hcard
  simpa [D] using hcard

end GridCut


-- Draft, not replayed yet. Intended appended after verified GridCut and checkerboard board source.



namespace PrimeOrthogonalCuts
open Finset
open scoped BigOperators
abbrev Cell := ℤ × ℤ

noncomputable def box (w h : ℕ) : Finset Cell :=
  (Ico (0 : ℤ) (w : ℤ)).product (Ico (0 : ℤ) (h : ℤ))

theorem mem_box {w h : ℕ} {z : Cell} :
    z ∈ box w h ↔ 0 ≤ z.1 ∧ z.1 < (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (h : ℤ) := by
  simp [box, and_assoc]

theorem box_card (w h : ℕ) : (box w h).card = w*h := by
  simp [box, Int.card_Ico]

theorem biUnion_inter_eq {ι : Type*} [DecidableEq ι]
    (tiles : ι → Finset Cell) (S T : Finset ι)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) :
    S.biUnion tiles ∩ T.biUnion tiles = (S∩T).biUnion tiles := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp hzS
    obtain ⟨j,hj,hjz⟩ := mem_biUnion.mp hzT
    have hij : i=j := by
      by_contra hn
      exact (Finset.disjoint_left.mp (hd i j hn)) hiz hjz
    subst j
    exact mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩,hiz⟩
  · intro hz
    obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp hz
    obtain ⟨hiS,hiT⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hiS,hiz⟩,
      mem_biUnion.mpr ⟨i,hiT,hiz⟩⟩

theorem union_card {ι : Type*} [DecidableEq ι]
    (p : ℕ) (tiles : ι → Finset Cell) (S : Finset ι)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) :
    (S.biUnion tiles).card = p*S.card := by
  classical
  have hpair : (↑S : Set ι).PairwiseDisjoint tiles := by
    intro i _ j _ hij
    exact hd i j hij
  rw [Finset.card_biUnion hpair]
  simp [hc, Nat.mul_comm]

/-- Adjacent bands covered by two collections of whole tiles constrain the
number of common tiles between the two corner-area bounds. -/
theorem orthogonal_band_bounds {ι : Type*} [DecidableEq ι]
    (p r t H K : ℕ) (tiles : ι → Finset Cell) (S T : Finset ι)
    (hr : r ≤ p) (ht : t ≤ p)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hs0 : box p r ⊆ S.biUnion tiles)
    (ht0 : box t p ⊆ T.biUnion tiles)
    (hs1 : S.biUnion tiles ⊆ box p H)
    (ht1 : T.biUnion tiles ⊆ box K p) :
    t*r ≤ p*(S∩T).card ∧ p*(S∩T).card ≤ K*H := by
  classical
  have hlow : box t r ⊆ S.biUnion tiles ∩ T.biUnion tiles := by
    intro z hz
    obtain ⟨hx0,hxt,hy0,hyr⟩ := mem_box.mp hz
    exact mem_inter.mpr ⟨hs0 (mem_box.mpr ⟨hx0,by omega,hy0,hyr⟩),
      ht0 (mem_box.mpr ⟨hx0,hxt,hy0,by omega⟩)⟩
  have hupp : S.biUnion tiles ∩ T.biUnion tiles ⊆ box K H := by
    intro z hz
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    obtain ⟨hx0,_,hy0,hyH⟩ := mem_box.mp (hs1 hzS)
    obtain ⟨_,hxK,_,_⟩ := mem_box.mp (ht1 hzT)
    exact mem_box.mpr ⟨hx0,hxK,hy0,hyH⟩
  have hlow' := card_le_card hlow
  have hupp' := card_le_card hupp
  rw [box_card, biUnion_inter_eq tiles S T hd, union_card p tiles _ hc hd] at hlow'
  rw [box_card, biUnion_inter_eq tiles S T hd, union_card p tiles _ hc hd] at hupp'
  exact ⟨hlow',hupp'⟩

/-- A prime square tiled by equal-area p-cell pieces cannot have two
perpendicular proper strips that are unions of whole tiles. -/
theorem no_orthogonal_full_strips {ι : Type*} [DecidableEq ι]
    (p r t : ℕ) (hp : p.Prime) (hr0 : 0<r) (hr : r<p)
    (ht0 : 0<t) (ht : t<p)
    (tiles : ι → Finset Cell) (S T : Finset ι)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hs : S.biUnion tiles=box p r)
    (ht' : T.biUnion tiles=box t p) : False := by
  have ⟨hl,hu⟩ := orthogonal_band_bounds p r t r t tiles S T
    (by omega) (by omega) hc hd (by rw [hs]) (by rw [ht'])
    (by rw [hs]) (by rw [ht'])
  have he : t*r=p*(S∩T).card := Nat.le_antisymm hl hu
  have hdiv : p ∣ t*r := ⟨(S∩T).card,he⟩
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact (not_le_of_gt ht) (Nat.le_of_dvd ht0 h)
  · exact (not_le_of_gt hr) (Nat.le_of_dvd hr0 h)

/-- Actual board tiling: any proper vertical guillotine cut forbids any
proper horizontal guillotine cut. No connectivity or congruence is needed. -/
theorem no_perpendicular_guillotine_cuts
    (p r t : ℕ) (hp : p.Prime) (hr0 : 0<r) (hr : r<p)
    (ht0 : 0<t) (ht : t<p)
    (tiles : Fin p → Finset Cell)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i,z∈tiles i) ↔ z∈box p p)
    (hsplit : ∀ i, (∀ z∈tiles i,z.2 < (r:ℤ)) ∨ (∀ z∈tiles i,(r:ℤ) ≤ z.2))
    (vsplit : ∀ i, (∀ z∈tiles i,z.1 < (t:ℤ)) ∨ (∀ z∈tiles i,(t:ℤ) ≤ z.1)) : False := by
  classical
  let S := (Finset.univ : Finset (Fin p)).filter (fun i => ∀ z∈tiles i,z.2 < (r:ℤ))
  let T := (Finset.univ : Finset (Fin p)).filter (fun i => ∀ z∈tiles i,z.1 < (t:ℤ))
  have hs : S.biUnion tiles=box p r := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp hz
      have hside := (mem_filter.mp hi).2 z hiz
      obtain ⟨hx0,hxp,hy0,_⟩ := mem_box.mp ((hb z).mp ⟨i,hiz⟩)
      exact mem_box.mpr ⟨hx0,hxp,hy0,hside⟩
    · intro hz
      obtain ⟨hx0,hxp,hy0,hyr⟩ := mem_box.mp hz
      obtain ⟨i,hiz⟩ := (hb z).mpr (mem_box.mpr ⟨hx0,hxp,hy0,by omega⟩)
      rcases hsplit i with hl | hu
      · exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,hiz⟩
      · exact False.elim (by have := hu z hiz; omega)
  have ht' : T.biUnion tiles=box t p := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp hz
      have hside := (mem_filter.mp hi).2 z hiz
      obtain ⟨hx0,_,hy0,hyp⟩ := mem_box.mp ((hb z).mp ⟨i,hiz⟩)
      exact mem_box.mpr ⟨hx0,hside,hy0,hyp⟩
    · intro hz
      obtain ⟨hx0,hxt,hy0,hyp⟩ := mem_box.mp hz
      obtain ⟨i,hiz⟩ := (hb z).mpr (mem_box.mpr ⟨hx0,by omega,hy0,hyp⟩)
      rcases vsplit i with hl | hu
      · exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,hiz⟩
      · exact False.elim (by have := hu z hiz; omega)
  exact no_orthogonal_full_strips p r t hp hr0 hr ht0 ht tiles S T hc hd hs ht'

/-- Counting boundary incidences forces all whole tiles lying in a narrow
bottom band to fill the band, provided the maximum possible contact length
cannot cover the board side with fewer than H tiles. -/
theorem force_bottom_band {ι : Type*} [DecidableEq ι]
    (p H M : ℕ) (hp : 0<p) (hH : 0<H)
    (tiles : ι → Finset Cell) (S : Finset ι)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hs : S.biUnion tiles ⊆ box p H)
    (hcover : p ≤ M*S.card)
    (hforce : M*(H-1)<p) :
    S.biUnion tiles = box p H := by
  have hsz := card_le_card hs
  rw [union_card p tiles S hc hd, box_card] at hsz
  have hcardle : S.card≤H := Nat.le_of_mul_le_mul_left hsz hp
  have hcardge : H≤S.card := by
    by_contra hn
    have hb : S.card≤H-1 := by omega
    exact (not_le_of_gt hforce) (hcover.trans (Nat.mul_le_mul_left M hb))
  have heq : S.card=H := le_antisymm hcardle hcardge
  apply Finset.eq_of_subset_of_card_le hs
  rw [union_card p tiles S hc hd,box_card,heq]

theorem force_left_band {ι : Type*} [DecidableEq ι]
    (p H M : ℕ) (hp : 0<p) (hH : 0<H)
    (tiles : ι → Finset Cell) (S : Finset ι)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hs : S.biUnion tiles ⊆ box H p)
    (hcover : p ≤ M*S.card)
    (hforce : M*(H-1)<p) :
    S.biUnion tiles = box H p := by
  have hsz := card_le_card hs
  rw [union_card p tiles S hc hd, box_card, Nat.mul_comm H p] at hsz
  have hcardle : S.card≤H := Nat.le_of_mul_le_mul_left hsz hp
  have hcardge : H≤S.card := by
    by_contra hn
    have hb : S.card≤H-1 := by omega
    exact (not_le_of_gt hforce) (hcover.trans (Nat.mul_le_mul_left M hb))
  have heq : S.card=H := le_antisymm hcardle hcardge
  apply Finset.eq_of_subset_of_card_le hs
  rw [union_card p tiles S hc hd,box_card,heq,Nat.mul_comm]

/-- Joint side constraints can force two forbidden whole-tile strips. -/
theorem no_forced_orthogonal_bands {ι : Type*} [DecidableEq ι]
    (p H K M N : ℕ) (hp : p.Prime)
    (hH0 : 0<H) (hH : H<p) (hK0 : 0<K) (hK : K<p)
    (tiles : ι → Finset Cell) (S T : Finset ι)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hs : S.biUnion tiles ⊆ box p H)
    (ht : T.biUnion tiles ⊆ box K p)
    (hscover : p ≤ M*S.card) (htcover : p ≤ N*T.card)
    (hsforce : M*(H-1)<p) (htforce : N*(K-1)<p) : False := by
  exact no_orthogonal_full_strips p H K hp hH0 hH hK0 hK tiles S T hc hd
    (force_bottom_band p H M hp.pos hH0 tiles S hc hd hs hscover hsforce)
    (force_left_band p K N hp.pos hK0 tiles T hc hd ht htcover htforce)

/-- Number of tiles required to cover a contact set, using only per-tile
contact cardinality limits. -/
theorem contact_cover_bound {ι : Type*} [DecidableEq ι]
    (tiles : ι → Finset Cell) (S : Finset ι) (C : Finset Cell) (M : ℕ)
    (hcover : C ⊆ S.biUnion tiles)
    (hmax : ∀ i∈S, (tiles i ∩ C).card ≤ M) :
    C.card ≤ M*S.card := by
  classical
  have h : C ⊆ S.biUnion (fun i => tiles i ∩ C) := by
    intro z hz
    obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp (hcover hz)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hiz,hz⟩⟩
  calc
    C.card ≤ (S.biUnion fun i => tiles i ∩ C).card := card_le_card h
    _ ≤ ∑ i∈S, (tiles i ∩ C).card := card_biUnion_le
    _ ≤ ∑ _i∈S,M := Finset.sum_le_sum hmax
    _ = M*S.card := by simp [Nat.mul_comm]

/-- Actual square-board tiling, with two independent bounds on normal
depth and contact cardinality. All tiles touching the respective walls
must fit in the respective bands and satisfy the contact bounds. -/
theorem no_joint_boundary_bands
    (p H K M N : ℕ) (hp : p.Prime)
    (hH0 : 0<H) (hH : H<p) (hK0 : 0<K) (hK : K<p)
    (tiles : Fin p → Finset Cell)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i,z∈tiles i) ↔ z∈box p p)
    (hbottom : ∀ i, (tiles i ∩ box p 1).Nonempty →
      tiles i ⊆ box p H ∧ (tiles i ∩ box p 1).card ≤ M)
    (hleft : ∀ i, (tiles i ∩ box 1 p).Nonempty →
      tiles i ⊆ box K p ∧ (tiles i ∩ box 1 p).card ≤ N)
    (hsforce : M*(H-1)<p) (htforce : N*(K-1)<p) : False := by
  classical
  let S := (Finset.univ : Finset (Fin p)).filter (fun i => (tiles i ∩ box p 1).Nonempty)
  let T := (Finset.univ : Finset (Fin p)).filter (fun i => (tiles i ∩ box 1 p).Nonempty)
  have hs : S.biUnion tiles ⊆ box p H := by
    intro z hz
    obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp hz
    exact (hbottom i (mem_filter.mp hi).2).1 hiz
  have ht : T.biUnion tiles ⊆ box K p := by
    intro z hz
    obtain ⟨i,hi,hiz⟩ := mem_biUnion.mp hz
    exact (hleft i (mem_filter.mp hi).2).1 hiz
  have hbcover : box p 1 ⊆ S.biUnion tiles := by
    intro z hz
    obtain ⟨hx0,hxp,hy0,hy1⟩ := mem_box.mp hz
    obtain ⟨i,hiz⟩ := (hb z).mpr (mem_box.mpr ⟨hx0,hxp,hy0,by omega⟩)
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨z,mem_inter.mpr ⟨hiz,hz⟩⟩⟩,hiz⟩
  have hlcover : box 1 p ⊆ T.biUnion tiles := by
    intro z hz
    obtain ⟨hx0,hx1,hy0,hyp⟩ := mem_box.mp hz
    obtain ⟨i,hiz⟩ := (hb z).mpr (mem_box.mpr ⟨hx0,by omega,hy0,hyp⟩)
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨z,mem_inter.mpr ⟨hiz,hz⟩⟩⟩,hiz⟩
  have hbc := contact_cover_bound tiles S (box p 1) M hbcover
    (fun i hi => (hbottom i (mem_filter.mp hi).2).2)
  have hlc := contact_cover_bound tiles T (box 1 p) N hlcover
    (fun i hi => (hleft i (mem_filter.mp hi).2).2)
  rw [box_card, Nat.mul_one] at hbc
  rw [box_card, Nat.one_mul] at hlc
  exact no_forced_orthogonal_bands p H K M N hp hH0 hH hK0 hK tiles S T hc hd
    hs ht hbc hlc hsforce htforce

/-- Near-square bounding-box sector: if every tile fits in an L by L box
and p>L(L-1), there cannot be a prime square tiling. -/
theorem no_near_square_sector
    (p L : ℕ) (hp : p.Prime) (hL0 : 0<L) (hL : L<p)
    (harea : L*(L-1)<p)
    (tiles : Fin p → Finset Cell)
    (hc : ∀ i, (tiles i).card=p)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i,z∈tiles i) ↔ z∈box p p)
    (hfit : ∀ i, ∃ a b : ℤ, ∀ z∈tiles i,
      a≤z.1 ∧ z.1<a+(L:ℤ) ∧ b≤z.2 ∧ z.2<b+(L:ℤ)) :
    False := by
  classical
  apply no_joint_boundary_bands p L L L L hp hL0 hL hL0 hL tiles hc hd hb _ _ harea harea
  · intro i hbot
    obtain ⟨a,b,hab⟩ := hfit i
    obtain ⟨z,hz⟩ := hbot
    obtain ⟨hzT,hzC⟩ := mem_inter.mp hz
    have hb0 : b≤0 := by
      have hh := (hab z hzT).2.2.1
      have hh' := (mem_box.mp hzC).2.2.2
      omega
    constructor
    · intro w hw
      obtain ⟨hx0,hxp,hy0,_⟩ := mem_box.mp ((hb w).mp ⟨i,hw⟩)
      have hy := (hab w hw).2.2.2
      exact mem_box.mpr ⟨hx0,hxp,hy0,by omega⟩
    · have hsub : tiles i ∩ box p 1 ⊆ (Ico a (a+(L:ℤ))).product (Ico (0:ℤ) 1) := by
        intro w hw
        obtain ⟨hwT,hwC⟩ := mem_inter.mp hw
        obtain ⟨hx0,hx1,_,_⟩ := hab w hwT
        obtain ⟨_,_,hy0,hy1⟩ := mem_box.mp hwC
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨hx0,hx1⟩,mem_Ico.mpr ⟨hy0,hy1⟩⟩
      have hcl := card_le_card hsub
      simpa [Finset.card_product,Int.card_Ico] using hcl
  · intro i hlf
    obtain ⟨a,b,hab⟩ := hfit i
    obtain ⟨z,hz⟩ := hlf
    obtain ⟨hzT,hzC⟩ := mem_inter.mp hz
    have ha0 : a≤0 := by
      have hh := (hab z hzT).1
      have hh' := (mem_box.mp hzC).2.1
      omega
    constructor
    · intro w hw
      obtain ⟨hx0,_,hy0,hyp⟩ := mem_box.mp ((hb w).mp ⟨i,hw⟩)
      have hx := (hab w hw).2.1
      exact mem_box.mpr ⟨hx0,by omega,hy0,hyp⟩
    · have hsub : tiles i ∩ box 1 p ⊆ (Ico (0:ℤ) 1).product (Ico b (b+(L:ℤ))) := by
        intro w hw
        obtain ⟨hwT,hwC⟩ := mem_inter.mp hw
        obtain ⟨_,_,hy0,hy1⟩ := hab w hwT
        obtain ⟨hx0,hx1,_,_⟩ := mem_box.mp hwC
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨hx0,hx1⟩,mem_Ico.mpr ⟨hy0,hy1⟩⟩
      have hcl := card_le_card hsub
      simpa [Finset.card_product,Int.card_Ico] using hcl

end PrimeOrthogonalCuts
namespace PrimeCombined
open scoped BigOperators
open GridCut (Cell Board axisValue Level Narrow CommonSpan Connected Congruent Straight)
open PrimeBoundaryCheckerboard

theorem wallLen_as_filter {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z) (i : Fin p) (v s : Bool) :
    wallLen tiles i (GridCut.sideIndex v s) =
      ((tiles i).filter fun z => axisValue v z = Level p s).card := by
  unfold wallLen
  congr 1
  ext z
  rw [Finset.mem_inter, Finset.mem_filter, GridCut.wall_member_iff p hp v s z]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · exact fun h => ⟨h.1,(hb z).mp ⟨i,h.1⟩,h.2⟩

theorem sideIndex_surj (s : Fin 4) :
    ∃ v h : Bool, GridCut.sideIndex v h=s := by
  fin_cases s
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩
  · exact ⟨false,false,rfl⟩
  · exact ⟨false,true,rfl⟩

theorem long_side_required {p : ℕ} (hp : 12<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) :
    ∃ i v s, 4≤((tiles i).filter fun z=>axisValue v z=Level p s).card := by
  classical
  by_contra! hn
  have hnarrow := GridCut.narrow_of_nonstraight tiles hcard ht hb
    (GridCut.nonstraight_all tiles hcong hns)
  have hcommon := GridCut.common_span_of_congruent tiles hcong
  obtain ⟨hTouch,hCorner⟩ := GridCut.automatic_incidence (by omega : 0<p)
    tiles ht hd hb hnarrow hcommon
  have hsumTouch : (∑ i : Fin p,touchCount (wallLen tiles i))≤p+4 := by
    have hpoint : ∀ i : Fin p, touchCount (wallLen tiles i) ≤
        1+(if touchCount (wallLen tiles i)=2 then (1:ℕ) else 0) := by
      intro i
      have ht' := hTouch i
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,indicator_count] at hsum
    norm_num at hsum
    omega
  have hmax : ∀ i s,wallLen tiles i s≤3 := by
    intro i s
    obtain ⟨v,h,rfl⟩ := sideIndex_surj s
    rw [wallLen_as_filter (by omega : 0<p) tiles hb i v h]
    have hh := hn i v h
    omega
  have hlocal (i : Fin p) : ∑ s : Fin 4,wallLen tiles i s ≤
      3*touchCount (wallLen tiles i) := by
    have hpt (s : Fin 4) : wallLen tiles i s≤3*(if 0<wallLen tiles i s then (1:ℕ) else 0) := by
      have h := hmax i s
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun s _=>hpt s)
    simpa only [← Finset.mul_sum,indicator_count,touchCount] using hs
  have hperim := four_wall_perimeter tiles (wall p) hd
    (fun s z hz => (hb z).mpr (wall_inside p (by omega : 0<p) s z hz)) (wall_card p)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _=>hlocal i)
  change (∑ i : Fin p,∑ s:Fin 4,(tiles i∩wall p s).card)≤
    ∑ i:Fin p, 3*touchCount (wallLen tiles i) at hsum
  rw [hperim,←Finset.mul_sum] at hsum
  omega

theorem combined {p : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) :
    (∀ j,∃ v q,((∀ x∈tiles j,q≤axisValue v x)∨(∀ x∈tiles j,axisValue v x≤q))∧
      ((tiles j).filter fun z=>axisValue v z=q).card%2=1∧
      ∀ a∈tiles j,∀ b∈tiles j,axisValue v a=q→axisValue v b=q→∀ z,
        axisValue v z=q→axisValue (!v) a≤axisValue (!v) z→axisValue (!v) z≤axisValue (!v) b→z∈tiles j)∧
    (12<p→∃ i v s,4≤((tiles i).filter fun z=>axisValue v z=Level p s).card)∧
    (¬∃ L:ℕ,0<L∧L<p∧L*(L-1)<p∧∀ i,∃ a b:ℤ,∀ z∈tiles i,
      a≤z.1∧z.1<a+L∧b≤z.2∧z.2<b+L) := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨?_,?_,?_⟩
  · intro j
    exact GridCut.odd_contiguous_extreme_face hp.pos ho tiles hcard ht hcong hd hb hns j
  · intro h
    exact long_side_required h tiles hcard ht hcong hd hb hns
  · rintro ⟨L,hL0,hL,harea,hfit⟩
    have hbox : ∀ z,(∃ i,z∈tiles i)↔z∈PrimeOrthogonalCuts.box p p := by
      intro z
      rw [PrimeOrthogonalCuts.mem_box]
      exact hb z
    exact PrimeOrthogonalCuts.no_near_square_sector p L hp hL0 hL harea tiles hcard hd hbox hfit
end PrimeCombined

/-- All three nontrivial global boundary restrictions, derived for the
actual prime square tiling. -/
theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro p t
  dsimp only
  intro hp hp5 ht hc hd hb hns
  exact PrimeCombined.combined hp hp5 t (fun i => (ht i).1) (fun i => (ht i).2.2) hc hd hb hns
