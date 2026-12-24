import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1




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
def region (x y : Int) (a : P) : Prop := a.1=x ∧ a.2 < y
def crossX (x : Int) (a b : P) : Nat :=
  ind ((a.1 ≤ x ∧ x < b.1) ∨ (b.1 ≤ x ∧ x < a.1))
def ray (x y : Int) (a b : P) : Nat :=
  ind (((a.1 ≤ x ∧ x < b.1) ∨ (b.1 ≤ x ∧ x < a.1)) ∧ a.2 < y)
def crossRegion (x y : Int) (a b : P) : Nat :=
  ind (((a.1=x ∧ a.2 < y) ∧ ¬(b.1=x ∧ b.2 < y)) ∨
       ((b.1=x ∧ b.2 < y) ∧ ¬(a.1=x ∧ a.2 < y)))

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
    crossRegion x y a b=ind (decide (a.1=x ∧ a.2 < y)≠decide (b.1=x ∧ b.2 < y)) := by
  unfold crossRegion ind
  by_cases ha : a.1=x ∧ a.2 < y <;> by_cases hb : b.1=x ∧ b.2 < y <;> simp [ha,hb]

theorem crossX_parity {a l z} (w : Walk a l z) (x : Int)
    (ha : a.1 ≤ x) (hz : x < z.1) :
    edgeSum (crossX x) a l%2=1 := by
  have he := edgeSum_congr w (crossX x) (fun u v => ind (decide (u.1 ≤ x)≠decide (v.1 ≤ x)))
    (fun u _ v _ _ => crossX_eq x u v)
  rw [he,walkParity (fun u => decide (u.1 ≤ x)) w]
  simp [ind,ha,show ¬z.1 ≤ x by omega]

theorem crossRegion_parity {a l z} (w : Walk a l z) (x y : Int)
    (ha : a.1≠x) (hz : z.1≠x) :
    edgeSum (crossRegion x y) a l%2=0 := by
  have he := edgeSum_congr w (crossRegion x y)
    (fun u v => ind (decide (u.1=x ∧ u.2 < y)≠decide (v.1=x ∧ v.2 < y)))
    (fun u _ v _ _ => crossRegion_eq x y u v)
  rw [he,walkParity (fun u => decide (u.1=x ∧ u.2 < y)) w]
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
    (bu : 0 ≤ u.1 ∧ u.1 < W) (bv : 0 ≤ v.1 ∧ v.1 < W)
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
    (bh : ∀ p∈a::l, 0 ≤ p.2 ∧ p.2 < H)
    (bv : ∀ p∈u::r, 0 ≤ p.1 ∧ p.1 < W)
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
  change edgeSum (ray u.1 u.2) a l % 2 = edgeSum (ray v.1 v.2) a l % 2 at hsum
  rw [hb,hm,htop,h1] at hsum
  omega

theorem grid_crossing {a l z u r v : _} (W H : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1=0) (hz : z.1=W-1)
    (hu : u.2=0) (hv : v.2=H-1)
    (bh : ∀ p∈a::l, 0 ≤ p.2 ∧ p.2 < H)
    (bv : ∀ p∈u::r, 0 ≤ p.1 ∧ p.1 < W)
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
  change edgeSum (ray u.1 u.2) a l % 2 = edgeSum (ray v.1 v.2) a l % 2 at hsum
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

namespace GridCrossing

theorem west_pos (p q : P) : ind (q.1 < p.1) ≤ 1 := by unfold ind; split <;> omega

def westCount (p : P) (l : List P) : Nat := edgeSum (fun u v => ind (v.1 < u.1)) p l

theorem west_budget {p l q} (w : Walk p l q) :
    2*(westCount p l : Int) + q.1-p.1 ≤ l.length := by
  induction w with
  | nil p => simp [westCount,edgeSum]
  | @cons p r q l adj w ih =>
    have hstep : 2*(ind (r.1 < p.1):Int)+r.1-p.1 ≤ 1 := by
      unfold Adj at adj
      unfold ind
      split <;> omega
    simp only [westCount,edgeSum,List.length_cons] at ih ⊢
    omega

theorem west_displacement {p l q} (w : Walk p l q) :
    p.1-q.1 ≤ (westCount p l : Int) := by
  induction w with
  | nil p => simp [westCount,edgeSum]
  | @cons p r q l adj w ih =>
    have hstep : p.1-r.1 ≤ (ind (r.1 < p.1):Int) := by
      unfold Adj at adj
      unfold ind
      split <;> omega
    simp only [westCount,edgeSum] at ih ⊢
    omega

theorem edge_append {p l q} (w : Walk p l q) (r : List P) (f : P→P→Nat) :
    edgeSum f p (l++r) = edgeSum f p l + edgeSum f q r := by
  induction w with
  | nil p => simp [edgeSum]
  | @cons p r' q l adj w ih =>
    simp [edgeSum,ih,Nat.add_assoc]

theorem west_append {p l q} (w : Walk p l q) (r : List P) :
    westCount p (l++r)=westCount p l+westCount q r :=
  edge_append w r _

theorem suffix_at {p l q} (w : Walk p l q) (z : P) (hz : z∈p::l) :
    ∃ r, Walk z r q ∧ (z::r).Sublist (p::l) := by
  induction w with
  | nil p =>
    simp at hz; subst z
    exact ⟨[],Walk.nil p,List.Sublist.refl _⟩
  | @cons p s q l adj w ih =>
    rcases List.mem_cons.mp hz with he|hm
    · subst z
      exact ⟨s::l,Walk.cons adj w,List.Sublist.refl _⟩
    · obtain ⟨r,wr,hs⟩ := ih hm
      exact ⟨r,wr,hs.cons p⟩

/-- Remove loops from any finite walk without leaving its set of vertices. -/
theorem simple_walk {p l q} (w : Walk p l q) :
    ∃ s, Walk p s q ∧ (p::s).Nodup ∧ ∀ z∈p::s, z∈p::l := by
  induction w with
  | nil p => exact ⟨[],Walk.nil p,by simp,by simp⟩
  | @cons p r q l adj w ih =>
    obtain ⟨s,hs,nd,hm⟩ := ih
    by_cases he : p∈r::s
    · obtain ⟨t,wt,hsub⟩ := suffix_at hs p he
      exact ⟨t,wt,nd.sublist hsub,fun z hz => List.mem_cons_of_mem p (hm z (hsub.subset hz))⟩
    · refine ⟨r::s,Walk.cons adj hs,(List.nodup_cons.mpr ⟨he,nd⟩),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with he'|hz'
      · exact List.mem_cons.mpr (Or.inl he')
      · exact List.mem_cons_of_mem p (hm z hz')

theorem split_at {p l q} (w : Walk p l q) (z : P) (hz : z∈p::l) :
    ∃ u v, l=u++v ∧ Walk p u z ∧ Walk z v q := by
  induction w with
  | nil p => simp at hz;subst z; exact ⟨[],[],rfl,Walk.nil p,Walk.nil p⟩
  | @cons p r q l adj w ih =>
    rcases List.mem_cons.mp hz with he|hm
    · subst z
      exact ⟨[],r::l,rfl,Walk.nil p,Walk.cons adj w⟩
    · obtain ⟨u,v,he,wu,wv⟩ := ih hm
      exact ⟨r::u,v,by simp [he],Walk.cons adj wu,wv⟩

theorem walk_vertex_displacement {p l q} (w : Walk p l q) (z : P) (hz : z∈p::l) :
    p.1-z.1 ≤ l.length ∧ z.1-p.1 ≤ l.length := by
  induction w with
  | nil p => simp at hz;subst z;simp
  | @cons p r q l adj w ih =>
    rcases List.mem_cons.mp hz with he|hm
    · subst z;simp;omega
    · have H := ih hm
      unfold Adj at adj
      simp
      omega

end GridCrossing

namespace GridCrossing

theorem adj_x_step {p r : P} (h : Adj p r) :
    p.1-1 ≤ r.1 ∧ r.1 ≤ p.1+1 := by unfold Adj at h;omega

theorem firstRight {p l q} (w : Walk p l q) (R : Int) (hp : p.1 ≤ R) (hq : R ≤ q.1) :
    ∃ z u v, l=u++v ∧ Walk p u z ∧ Walk z v q ∧ z.1=R ∧
      (∀ t∈p::u, t.1 ≤ R) := by
  induction w with
  | nil p =>
    exact ⟨p,[],[],rfl,Walk.nil p,Walk.nil p,by omega,by simpa using hp⟩
  | @cons p r q l adj w ih =>
    by_cases he : p.1=R
    · exact ⟨p,[],r::l,rfl,Walk.nil p,Walk.cons adj w,he,by simpa using hp⟩
    · have hr : r.1 ≤ R := by have h := adj_x_step adj;omega
      obtain ⟨z,u,v,hEq,h1,h2,hz,hBound⟩ := ih hr hq
      refine ⟨z,r::u,v,by simp [hEq],Walk.cons adj h1,h2,hz,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hp
      · exact hBound t ht

theorem lastLeft {p l q} (w : Walk p l q) (L : Int)
    (hp : ∃ z∈p::l, z.1 ≤ L) (hq : L < q.1) :
    ∃ z u v, l=u++v ∧ Walk p u z ∧ Walk z v q ∧ z.1=L ∧
      (∀ t∈v, L < t.1) := by
  induction w with
  | nil p => obtain ⟨z,hz,hl⟩ := hp; simp at hz;subst z;omega
  | @cons p r q l adj w ih =>
    by_cases he : ∃ z∈r::l, z.1 ≤ L
    · obtain ⟨z,u,v,hEq,h1,h2,hz,hBound⟩ := ih he hq
      exact ⟨z,r::u,v,by simp [hEq],Walk.cons adj h1,h2,hz,hBound⟩
    · have hp' : p.1 ≤ L := by
        obtain ⟨z,hz,hl⟩ := hp
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hl
        · exact False.elim (he ⟨z,hz,hl⟩)
      have hf : ∀ t∈r::l, L < t.1 := by
        intro t ht
        by_cases h : t.1 ≤ L
        · exact False.elim (he ⟨t,ht,h⟩)
        · omega
      have heq : p.1=L := by
        have hr := hf r (by simp)
        have h := adj_x_step adj
        omega
      exact ⟨p,[],r::l,rfl,Walk.nil p,Walk.cons adj w,heq,hf⟩

structure ExtractResult (p : P) (l : List P) (q : P) (L R : Int) where
  left : P
  right : P
  pre : List P
  crossing : List P
  post : List P
  eq : l=pre++crossing++post
  preWalk : Walk p pre left
  crossWalk : Walk left crossing right
  postWalk : Walk right post q
  leftX : left.1=L
  rightX : right.1=R
  leftOnly : ∀ t∈crossing, L < t.1
  bounds : ∀ t∈left::crossing, L ≤ t.1 ∧ t.1 ≤ R

theorem extract_crossing {p l q} (w : Walk p l q) (L R : Int)
    (hL : p.1 ≤ L) (hR : R ≤ q.1) (hLR : L < R) : Nonempty (ExtractResult p l q L R) := by
  obtain ⟨z,u,v,he,wu,wv,hz,hbound⟩ := firstRight w R (by omega) hR
  obtain ⟨t,r,s,he',wr,ws,ht,hleft⟩ := lastLeft wu L ⟨p,by simp,hL⟩ (by omega)
  refine ⟨⟨t,z,r,s,v,by rw [he,he'],wr,ws,wv,ht,hz,hleft,?_⟩⟩
  intro x hx
  have hU : x∈p::u := by
    rw [he']
    rcases List.mem_cons.mp hx with rfl|hx
    · have hm := terminal_mem wr
      rcases List.mem_cons.mp hm with heq|hm
      · simp [heq]
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hUpper := hbound x hU
  have hLower : L ≤ x.1 := by
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · have h := hleft x hx;omega
  exact ⟨hLower,hUpper⟩

theorem extracted_west {p l q L R} (w : Walk p l q) (E : ExtractResult p l q L R) :
    westCount p l=westCount p E.pre+westCount E.left E.crossing+westCount E.right E.post := by
  calc
    westCount p l = westCount p (E.pre++E.crossing++E.post) := congrArg (westCount p) E.eq
    _ = _ := by rw [west_append (walk_append E.preWalk E.crossWalk),west_append E.preWalk]
  
theorem deep_vertex {p l q L R} (w : Walk p l q) (E : ExtractResult p l q L R)
    (z : P) (hz : z∈p::l)
    (ha : L+(westCount p l : Int) < z.1) (hb : z.1 < R-(westCount p l : Int)) :
    z∈E.left::E.crossing := by
  have hW := extracted_west w E
  rw [E.eq,List.mem_cons,List.mem_append,List.mem_append] at hz
  have hcase : z∈p::E.pre ∨ z∈E.crossing ∨ z∈E.post := by
    rcases hz with h|h|h
    · exact Or.inl (List.mem_cons.mpr (Or.inl h))
    · rcases h with h|h
      · exact Or.inl (List.mem_cons.mpr (Or.inr h))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hcase with hp|hc|hq
  · obtain ⟨u,v,he,wu,wv⟩ := split_at E.preWalk z hp
    have hWest : westCount p E.pre=westCount p u+westCount z v := by rw [he,west_append wu]
    have hd := west_displacement wv
    rw [E.leftX] at hd
    omega
  · exact List.mem_cons_of_mem _ hc
  · obtain ⟨u,v,he,wu,wv⟩ := split_at E.postWalk z (List.mem_cons_of_mem _ hq)
    have hWest : westCount E.right E.post=westCount E.right u+westCount z v := by rw [he,west_append wu]
    have hd := west_displacement wu
    rw [E.rightX] at hd
    omega

end GridCrossing

namespace GridCrossing

theorem nodup_subset_length {α : Type} [DecidableEq α] (s t : List α)
    (hn : s.Nodup) (hs : ∀ x∈s, x∈t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    have hx : x∈t := hs x (by simp)
    have hsub : ∀ z∈xs, z∈t.erase x := by
      intro z hz
      have hne : z≠x := by intro he;subst z;exact h.1 hz
      exact (List.mem_erase_of_ne hne).mpr (hs z (by simp [hz]))
    have hlen := ih (t.erase x) h.2 hsub
    rw [List.length_erase_of_mem hx] at hlen
    have ht : 0 < t.length := List.length_pos_of_mem hx
    simp;omega

theorem firstHit {p l q} (w : Walk p l q) (target : List P) (hq : q∈target) :
    ∃ z u v off, l=u++v ∧ Walk p u z ∧ Walk z v q ∧ z∈target ∧
      p::u=off++[z] ∧ (∀ x∈off, x∉target) := by
  induction w with
  | nil p => exact ⟨p,[],[],[],rfl,Walk.nil p,Walk.nil p,hq,by simp,by simp⟩
  | @cons p r q l adj w ih =>
    by_cases hp : p∈target
    · exact ⟨p,[],r::l,[],rfl,Walk.nil p,Walk.cons adj w,hp,by simp,by simp⟩
    · obtain ⟨z,u,v,off,he,h1,h2,hz,hOff,hNo⟩ := ih hq
      refine ⟨z,r::u,v,p::off,by simp [he],Walk.cons adj h1,h2,hz,by simp [hOff],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hp
      · exact hNo x hx

/-- A cell in a connected n-cell family reaches a simple target path by
at most the number of vertices outside the path. This theorem takes an
arbitrary walk to any target vertex and derives the short attachment. -/
theorem short_attach (tile target : List P) (ht : target.Nodup)
    (htile : ∀ z∈target, z∈tile)
    {p l q} (w : Walk p l q) (hq : q∈target)
    (hw : ∀ z∈p::l, z∈tile) :
    ∃ z u, Walk p u z ∧ z∈target ∧ u.length+target.length ≤ tile.length ∧
      (∀ x∈p::u, x∈tile) := by
  obtain ⟨s,ws,hnd,hm⟩ := simple_walk w
  obtain ⟨z,u,v,off,he,wu,wv,hz,hOff,hNo⟩ := firstHit ws target hq
  have hpre : ∀ x∈p::u, x∈p::s := by
    intro x hx
    rw [he]
    rcases List.mem_cons.mp hx with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hpreSub : (p::u).Sublist (p::s) := by
    rw [he]
    exact (List.sublist_append_left u v).cons₂ p
  have hpreND := hnd.sublist hpreSub
  rw [hOff] at hpreND
  have hoffND : off.Nodup := by
    exact hpreND.sublist (List.sublist_append_left off [z])
  have hBoth : (off++target).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_append]
    exact ⟨hoffND,ht,fun x hx y hy he => hNo x hx (he ▸ hy)⟩
  have hbothSub : ∀ x∈off++target, x∈tile := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · have hxpre : x∈p::u := by rw [hOff];exact List.mem_append_left _ h
      exact hw x (hm x (hpre x hxpre))
    · exact htile x h
  have hc := nodup_subset_length (off++target) tile hBoth hbothSub
  have hl := congrArg List.length hOff
  simp at hl
  refine ⟨z,u,wu,hz,?_,fun x hx=>hw x (hm x (hpre x hx))⟩
  simp only [List.length_append] at hc
  omega

theorem walk_nodup_budget {p l q} (w : Walk p l q) (tile : List P)
    (nd : (p::l).Nodup) (hm : ∀ z∈p::l,z∈tile) (n a : Nat)
    (hn : tile.length=n) (hx : q.1-p.1=(n:Int)-(a:Int)-1) :
    (p::l).length ≤ n ∧ n-(p::l).length+2*westCount p l ≤ a := by
  have hb := nodup_subset_length (p::l) tile nd hm
  rw [hn] at hb
  have hw := west_budget w
  simp only [List.length_cons] at hb ⊢
  omega

/-- Attachment to a deep longitudinal crossing, with the exact combined
offpath and westward budgets. -/
theorem attach_deep {p l q L R : _} (w : Walk p l q) (E : ExtractResult p l q L R)
    (tile : List P) (n a : Nat) (hn : tile.length=n)
    (nd : (p::l).Nodup) (hm : ∀ z∈p::l,z∈tile)
    (hx : q.1-p.1=(n:Int)-(a:Int)-1)
    {c k t : _} (attach : Walk c k t) (ht : t∈p::l)
    (hk : ∀ z∈c::k, z∈tile)
    (hcL : L+(a:Int)+1 ≤ c.1) (hcR : c.1 ≤ R-(a:Int)-1) :
    ∃ z u, Walk c u z ∧ z∈E.left::E.crossing ∧
      (∀ x∈c::u, x∈tile ∧ L ≤ x.1 ∧ x.1 ≤ R) := by
  have hb := walk_nodup_budget w tile nd hm n a hn hx
  obtain ⟨z,u,wu,hz,hlen,hu⟩ := short_attach tile (p::l) nd hm attach ht hk
  have hl : u.length ≤ n-(p::l).length := by rw [hn] at hlen;omega
  have hd := walk_vertex_displacement wu z (terminal_mem wu)
  have hzL : L+(westCount p l : Int) < z.1 := by omega
  have hzR : z.1 < R-(westCount p l : Int) := by omega
  refine ⟨z,u,wu,deep_vertex w E z hz hzL hzR,?_⟩
  intro x hxu
  have hd' := walk_vertex_displacement wu x hxu
  exact ⟨hu x hxu,by omega,by omega⟩

end GridCrossing

namespace GridCrossing

theorem adj_symm {p q : P} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inr (Or.inl ⟨h1,h2.symm⟩)
  · exact Or.inl ⟨h1,h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1.symm,h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm,h2⟩))

theorem reverse_walk {p l q} (w : Walk p l q) :
    ∃ r, Walk q r p ∧ q::r=(p::l).reverse := by
  induction w with
  | nil p => exact ⟨[],Walk.nil p,by simp⟩
  | @cons p r q l adj w ih =>
    obtain ⟨s,ws,he⟩ := ih
    have lastStep : Walk r [p] p := Walk.cons (adj_symm adj) (Walk.nil p)
    refine ⟨s++[p],walk_append ws lastStep,?_⟩
    rw [List.reverse_cons,←he]
    rfl

theorem vertical_up (x y : Int) (k : Nat) :
    ∃ l, Walk (x,y) l (x,y+k) ∧
      (∀ p∈(x,y)::l, p.1=x ∧ y ≤ p.2 ∧ p.2 ≤ y+k) := by
  induction k with
  | zero => exact ⟨[],by simp;exact Walk.nil _,by simp⟩
  | succ k ih =>
    obtain ⟨l,w,hB⟩ := ih
    have he : Adj (x,y+k) (x,y+↑(k+1)) := by right;right;left;simp;omega
    have w' : Walk (x,y+k) [(x,y+↑(k+1))] (x,y+↑(k+1)) := Walk.cons he (Walk.nil _)
    refine ⟨l++[(x,y+↑(k+1))],walk_append w w',?_⟩
    intro p hp
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h
    · subst p;simp;omega
    · have H := hB p (List.mem_cons_of_mem _ h)
      exact ⟨H.1,H.2.1,by omega⟩
    · subst p;simp;omega

theorem lowest_crossing_blocks
    (L R H : Int)
    (lo hi : P) (loPath hiPath : List P) (loEnd hiEnd : P)
    (wlo : Walk lo loPath loEnd) (whi : Walk hi hiPath hiEnd)
    (loX : lo.1=L) (loRX : loEnd.1=R) (hiX : hi.1=L)
    (order : lo.2 < hi.2) (loOnly : ∀ z∈loPath,L < z.1)
    (loBd : ∀ z∈lo::loPath, 0 ≤ z.2 ∧ z.2 ≤ H-1)
    (hiBd : ∀ z∈hi::hiPath, L ≤ z.1 ∧ z.1 ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ H-1)
    (disj : ∀ x∈lo::loPath, ∀ y∈hi::hiPath, x≠y)
    (c z : P) (attach : List P) (wa : Walk c attach z) (cz : c.2=0)
    (hz : z∈hi::hiPath)
    (atBd : ∀ x∈c::attach,L ≤ x.1 ∧ x.1 ≤ R)
    (atDisj : ∀ x∈lo::loPath, ∀ y∈c::attach,x≠y) : False := by
  obtain ⟨u,v,hEq,wu,wv⟩ := split_at whi z hz
  obtain ⟨rev,wr,hr⟩ := reverse_walk wu
  have hbhi := hiBd hi (by simp)
  let k := (H-1-hi.2).toNat
  have hk : (k:Int)=H-1-hi.2 := by dsimp [k];omega
  obtain ⟨ray,wRay,hRay⟩ := vertical_up L hi.2 k
  have he : (L,hi.2)=hi := by rcases hi with ⟨x,y⟩;simp at hiX;subst x;rfl
  have heTop : (L,hi.2+(k:Int))=(L,H-1) := by rw [hk];congr 1;omega
  rw [he,heTop] at wRay
  have walkFull := walk_append (walk_append wa wr) wRay
  have revMem (x : P) (hx : x∈z::rev) : x∈hi::hiPath := by
    rw [hr,List.mem_reverse] at hx
    rw [hEq]
    rcases List.mem_cons.mp hx with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  apply band_crossing L R wlo walkFull (by omega) (by omega)
  · intro p hp
    simpa [cz] using loBd p hp
  · intro p hp
    simp only [List.mem_cons,List.mem_append] at hp
    rcases hp with hp|hp|hp
    · subst p; exact atBd c (by simp)
    · rcases hp with hp|hp
      · exact atBd p (List.mem_cons_of_mem _ hp)
      · have b := hiBd p (revMem p (List.mem_cons_of_mem _ hp))
        exact ⟨b.1,b.2.1⟩
    · have b := hRay p (List.mem_cons_of_mem _ hp)
      rw [b.1]
      have hu := loBd lo (by simp)
      have hR : L ≤ R := by
        have hb := hiBd hi (by simp);omega
      omega
  · intro p hp q hq
    simp only [List.mem_cons,List.mem_append] at hq
    rcases hq with hq|hq|hq
    · subst q;exact atDisj p hp c (by simp)
    · rcases hq with hq|hq
      · exact atDisj p hp q (List.mem_cons_of_mem _ hq)
      · exact disj p hp q (revMem q (List.mem_cons_of_mem _ hq))
    · have b := hRay q (List.mem_cons_of_mem _ hq)
      intro heq
      have hleft : p.1=L := heq ▸ b.1
      have hpq : p.2=q.2 := congrArg Prod.snd heq
      rcases List.mem_cons.mp hp with heq'|hp'
      · have hpy : p.2=lo.2 := by rw [heq']
        have hqy : hi.2 ≤ q.2 := b.2.1
        omega
      · have hh := loOnly p hp'
        omega

end GridCrossing

namespace WidthLinear
open GridCrossing

def inBoard (n : Nat) (p : P) : Prop :=
  0 ≤ p.1 ∧ p.1 < (n:Int) ∧ 0 ≤ p.2 ∧ p.2 < (n:Int)

structure Family (α : Type) (n a : Nat) (ids : List α) (cells : α→List P) (hor : α→Bool) where
  left : α→P
  right : α→P
  size : ∀ t∈ids, (cells t).length=n
  count : ids.length=n
  nodup : ids.Nodup
  within : ∀ t∈ids, ∀ p∈cells t, inBoard n p
  cover : ∀ p, inBoard n p → ∃ t∈ids, p∈cells t
  disjoint : ∀ t∈ids, ∀ s∈ids, t≠s → ∀ p∈cells t, ∀ q∈cells s, p≠q
  connected : ∀ t∈ids, ∀ p∈cells t, ∀ q∈cells t,
    ∃ l, Walk p l q ∧ ∀ z∈p::l, z∈cells t
  leftMem : ∀ t∈ids, left t∈cells t
  rightMem : ∀ t∈ids, right t∈cells t
  widthH : ∀ t∈ids, hor t=true → (right t).1-(left t).1=(n:Int)-(a:Int)-1
  widthV : ∀ t∈ids, hor t=false → (right t).2-(left t).2=(n:Int)-(a:Int)-1
  spreadH : ∀ t∈ids, hor t=true → ∀ p∈cells t, ∀ q∈cells t, p.2 ≤ q.2+(a:Int)
  spreadV : ∀ t∈ids, hor t=false → ∀ p∈cells t, ∀ q∈cells t, p.1 ≤ q.1+(a:Int)

theorem endsH {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (t : α) (ht : t∈ids) (hh : hor t=true) :
    (F.left t).1 ≤ (a:Int) ∧ (n:Int)-a-1 ≤ (F.right t).1 := by
  have hL := F.within t ht _ (F.leftMem t ht)
  have hR := F.within t ht _ (F.rightMem t ht)
  have hW := F.widthH t ht hh
  unfold inBoard at hL hR
  omega

theorem endsV {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (t : α) (ht : t∈ids) (hh : hor t=false) :
    (F.left t).2 ≤ (a:Int) ∧ (n:Int)-a-1 ≤ (F.right t).2 := by
  have hL := F.within t ht _ (F.leftMem t ht)
  have hR := F.within t ht _ (F.rightMem t ht)
  have hW := F.widthV t ht hh
  unfold inBoard at hL hR
  omega

theorem either_near {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) :
    (∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1) ∨
    (∀ t∈ids, hor t=true → ∃ p∈cells t, p.2 < (a:Int) ∨ (n:Int)-a ≤ p.2) := by
  classical
  by_cases hV : ∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1
  · exact Or.inl hV
  by_cases hH : ∀ t∈ids, hor t=true → ∃ p∈cells t, p.2 < (a:Int) ∨ (n:Int)-a ≤ p.2
  · exact Or.inr hH
  exfalso
  simp only [Classical.not_forall,Classical.not_imp,not_exists,not_and,not_or] at hV hH
  obtain ⟨v,hv,hvH,hvb⟩ := hV
  obtain ⟨h,hh,hhH,hhb⟩ := hH
  obtain ⟨l,hl,hlm⟩ := F.connected h hh _ (F.leftMem h hh) _ (F.rightMem h hh)
  obtain ⟨r,hr,hrm⟩ := F.connected v hv _ (F.leftMem v hv) _ (F.rightMem v hv)
  have hends := endsH F h hh hhH
  have vends := endsV F v hv hvH
  apply band_crossing (a:Int) ((n:Int)-a-1) hl hr hends.1 hends.2
  · intro p hp
    have b := hhb p (hlm p hp)
    omega
  · intro p hp
    have b := hvb p (hrm p hp)
    omega
  · intro p hp q hq
    apply F.disjoint h hh v hv (by intro he;subst v;simp_all) p (hlm p hp) q (hrm q hq)

theorem protected_col {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor)
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1)
    (t : α) (ht : t∈ids) (hh : hor t=false) (z : P) (hz : z∈cells t) :
    z.1 < (2*a:Int) ∨ (n:Int)-2*a ≤ z.1 := by
  obtain ⟨p,hp,hside⟩ := near t ht hh
  have h1 := F.spreadV t ht hh p hp z hz
  have h2 := F.spreadV t ht hh z hz p hp
  omega

structure CrossData {α : Type} (n a : Nat) (cells : α→List P) (t : α)
    (p q : P) where
  path : List P
  walk : Walk p path q
  nodup : (p::path).Nodup
  mem : ∀ z∈p::path, z∈cells t
  extract : ExtractResult p path q (2*a:Int) ((n:Int)-2*a-1)

theorem choose_cross {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 4*a+1 < n)
    (t : α) (ht : t∈ids) (hh : hor t=true) :
    Nonempty (CrossData n a cells t (F.left t) (F.right t)) := by
  obtain ⟨l,w,hm⟩ := F.connected t ht _ (F.leftMem t ht) _ (F.rightMem t ht)
  obtain ⟨s,ws,nd,hsub⟩ := simple_walk w
  have he := endsH F t ht hh
  obtain ⟨E⟩ := extract_crossing ws (2*a:Int) ((n:Int)-2*a-1) (by omega) (by omega) (by omega)
  exact ⟨⟨s,ws,nd,fun z hz=>hm z (hsub z hz),E⟩⟩

theorem list_min_score {α : Type} (f : α→Int) (ls : List α) (hne : ls≠[]) :
    ∃ t∈ls, ∀ s∈ls, f t ≤ f s := by
  induction ls with
  | nil => contradiction
  | cons t ts ih =>
    by_cases hts : ts=[]
    · subst ts
      exact ⟨t,by simp,by simp⟩
    · obtain ⟨u,hu,hmin⟩ := ih hts
      by_cases he : f t ≤ f u
      · refine ⟨t,by simp,?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · omega
        · have h := hmin s hs;omega
      · refine ⟨u,by simp [hu],?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · omega
        · exact hmin s hs

theorem extracted_mem {p l q L R} (E : ExtractResult p l q L R) (z : P)
    (hz : z∈E.left::E.crossing) : z∈p::l := by
  have h : z∈p::(E.pre++E.crossing++E.post) := by
    rcases List.mem_cons.mp hz with he|hz'
    · rw [he]
      have hm := terminal_mem E.preWalk
      rcases List.mem_cons.mp hm with he'|hm'
      · exact List.mem_cons.mpr (Or.inl he')
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hm'))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hz'))
  exact (congrArg (fun r => z∈p::r) E.eq).mpr h

theorem bottom_run {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 6*a+2 < n)
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1) :
    ∃ t∈ids, hor t=true ∧ ∀ x : Int, (3*a:Int)+1 ≤ x → x ≤ (n:Int)-3*a-2 → (x,0)∈cells t := by
  classical
  let H := ids.filter hor
  have Hne : H≠[] := by
    obtain ⟨t,ht,hm⟩ := F.cover ((2*a:Int),0) (by unfold inBoard;simp;omega)
    have htH : hor t=true := by
      cases htH : hor t
      · have h := protected_col F near t ht htH _ hm; simp at h;omega
      · rfl
    have h : t∈H := List.mem_filter.mpr ⟨ht,htH⟩
    intro he;rw [he] at h;simp at h
  let data (t : α) (ht : t∈H) : CrossData n a cells t (F.left t) (F.right t) :=
    Classical.choice (choose_cross F (by omega) t (List.mem_filter.mp ht).1 (List.mem_filter.mp ht).2)
  let score (t : α) : Int := if ht:t∈H then (data t ht).extract.left.2 else 0
  obtain ⟨t0,ht0,hmin⟩ := list_min_score score H Hne
  let d0 := data t0 ht0
  have t0id := (List.mem_filter.mp ht0).1
  refine ⟨t0,t0id,(List.mem_filter.mp ht0).2,?_⟩
  intro x hxL hxR
  obtain ⟨t,ht,hm⟩ := F.cover (x,0) (by unfold inBoard;simp;omega)
  by_cases he : t=t0
  · simpa [he] using hm
  · exfalso
    have htH : hor t=true := by
      cases htH : hor t
      · have h := protected_col F near t ht htH _ hm;simp at h;omega
      · rfl
    have htF : t∈H := List.mem_filter.mpr ⟨ht,htH⟩
    let d := data t htF
    have hle : d0.extract.left.2 ≤ d.extract.left.2 := by
      have h := hmin t htF
      simpa [score,ht0,htF,d0,d] using h
    have hstrict : d0.extract.left.2 < d.extract.left.2 := by
      by_cases heq : d0.extract.left.2=d.extract.left.2
      · have hh : d0.extract.left=d.extract.left :=
          Prod.ext (d0.extract.leftX.trans d.extract.leftX.symm) heq
        have hs0 : d0.extract.left∈cells t0 := d0.mem _ (extracted_mem d0.extract _ (by simp))
        have hs : d.extract.left∈cells t := d.mem _ (extracted_mem d.extract _ (by simp))
        exact False.elim (F.disjoint t0 t0id t ht (Ne.symm he) _ hs0 _ hs hh)
      · omega
    obtain ⟨k,wk,hk⟩ := F.connected t ht _ hm _ (F.leftMem t ht)
    obtain ⟨z,u,wu,hz,hu⟩ := attach_deep d.walk d.extract (cells t) n a (F.size t ht)
      d.nodup d.mem (F.widthH t ht htH) wk (by simp) hk (by simp;omega) (by simp;omega)
    have extractMem (s : α) (hs : s∈H) (r : P) (hr : r∈(data s hs).extract.left::(data s hs).extract.crossing) : r∈cells s :=
      (data s hs).mem _ (extracted_mem (data s hs).extract r hr)
    refine lowest_crossing_blocks (2*a:Int) ((n:Int)-2*a-1) (n:Int)
      d0.extract.left d.extract.left d0.extract.crossing d.extract.crossing d0.extract.right d.extract.right
      d0.extract.crossWalk d.extract.crossWalk d0.extract.leftX d0.extract.rightX d.extract.leftX
      hstrict d0.extract.leftOnly ?_ ?_ ?_ (x,(0:Int)) z u wu rfl hz ?_ ?_
    · intro p hp
      have h := F.within t0 t0id p (extractMem t0 ht0 p hp)
      unfold inBoard at h
      omega
    · intro p hp
      have h := F.within t ht p (extractMem t htF p hp)
      have hb := d.extract.bounds p hp
      unfold inBoard at h
      exact ⟨hb.1,hb.2,h.2.2.1,by omega⟩
    · intro p hp q hq
      exact F.disjoint t0 t0id t ht (Ne.symm he) p (extractMem t0 ht0 p hp) q (extractMem t htF q hq)
    · intro p hp
      exact (hu p hp).2
    · intro p hp q hq
      exact F.disjoint t0 t0id t ht (Ne.symm he) p (extractMem t0 ht0 p hp) q (hu q hq).1

end WidthLinear

namespace WidthLinear
open GridCrossing

theorem map_nodup_inj {α β : Type} (f : α→β) (ls : List α) (hnd : ls.Nodup)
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

theorem inject_range_bound {α : Type} (ls : List α) (hn : ls.Nodup) (k : Nat)
    (f : α→Nat) (hbound : ∀ t∈ls, f t < k)
    (hinj : ∀ t∈ls, ∀ s∈ls, f t=f s → t=s) : ls.length ≤ k := by
  have hnd := map_nodup_inj f ls hn hinj
  have hsub : ∀ z∈ls.map f, z∈List.range k := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (hbound t ht)
  simpa using nodup_subset_length (ls.map f) (List.range k) hnd hsub

theorem xhit {p l q} (w : Walk p l q) (x : Int) (hp : p.1 ≤ x) (hq : x ≤ q.1) :
    ∃ z∈p::l, z.1=x := by
  induction w with
  | nil p => exact ⟨p,by simp,by omega⟩
  | @cons p r q l adj w ih =>
    by_cases he : p.1=x
    · exact ⟨p,by simp,he⟩
    · have hr : r.1 ≤ x := by have h := adj_x_step adj;omega
      obtain ⟨z,hz,heq⟩ := ih hr hq
      exact ⟨z,List.mem_cons_of_mem _ hz,heq⟩

theorem yhit {p l q} (w : Walk p l q) (y : Int) (hp : p.2 ≤ y) (hq : y ≤ q.2) :
    ∃ z∈p::l, z.2=y := by
  induction w with
  | nil p => exact ⟨p,by simp,by omega⟩
  | @cons p r q l adj w ih =>
    by_cases he : p.2=y
    · exact ⟨p,by simp,he⟩
    · have hr : r.2 ≤ y := by unfold Adj at adj;omega
      obtain ⟨z,hz,heq⟩ := ih hr hq
      exact ⟨z,List.mem_cons_of_mem _ hz,heq⟩

def swapP (p : P) : P := (p.2,p.1)
theorem swap_invol (p : P) : swapP (swapP p)=p := by cases p;rfl
theorem adj_swap {p q : P} (h : Adj p q) : Adj (swapP p) (swapP q) := by
  unfold Adj swapP at *
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h2,h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2,h1⟩))
  · exact Or.inl ⟨h2,h1⟩
  · exact Or.inr (Or.inl ⟨h2,h1⟩)

theorem walk_swap {p l q} (w : Walk p l q) :
    Walk (swapP p) (l.map swapP) (swapP q) := by
  induction w with
  | nil p => exact Walk.nil _
  | cons adj w ih => exact Walk.cons (adj_swap adj) ih

theorem board_swap (n : Nat) (p : P) : inBoard n (swapP p) ↔ inBoard n p := by
  unfold inBoard swapP
  omega

def swapFamily {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) :
    Family α n a ids (fun t=>(cells t).map swapP) (fun t=> !(hor t)) where
  left t := swapP (F.left t)
  right t := swapP (F.right t)
  size t ht := by rw [List.length_map]; exact F.size t ht
  count := F.count
  nodup := F.nodup
  within := by
    intro t ht p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact (board_swap n z).mpr (F.within t ht z hz)
  cover := by
    intro p hp
    obtain ⟨t,ht,hp'⟩ := F.cover (swapP p) ((board_swap n p).mpr hp)
    exact ⟨t,ht,List.mem_map.mpr ⟨swapP p,hp',swap_invol p⟩⟩
  disjoint := by
    intro t ht s hs hne p hp q hq he
    obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
    exact F.disjoint t ht s hs hne p0 hp0 q0 hq0 (by simpa only [swap_invol] using congrArg swapP he)
  connected := by
    intro t ht p hp q hq
    obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
    obtain ⟨l,w,hm⟩ := F.connected t ht p0 hp0 q0 hq0
    refine ⟨l.map swapP,walk_swap w,?_⟩
    intro z hz
    rw [←List.map_cons] at hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨v,hm v hv,rfl⟩
  leftMem := by intro t ht; exact List.mem_map.mpr ⟨_, F.leftMem t ht,rfl⟩
  rightMem := by intro t ht; exact List.mem_map.mpr ⟨_, F.rightMem t ht,rfl⟩
  widthH := by intro t ht hh; exact F.widthV t ht (by simpa using hh)
  widthV := by intro t ht hh; exact F.widthH t ht (by simpa using hh)
  spreadH := by
    intro t ht hh p hp q hq
    obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
    exact F.spreadV t ht (by simpa using hh) p0 hp0 q0 hq0
  spreadV := by
    intro t ht hh p hp q hq
    obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
    exact F.spreadH t ht (by simpa using hh) p0 hp0 q0 hq0

theorem count_orientations {α : Type} (ids : List α) (hor : α→Bool) :
    (ids.filter hor).length+(ids.filter (fun t=> !(hor t))).length=ids.length := by
  induction ids with
  | nil => simp
  | cons t ts ih => cases h : hor t <;> simp [h] <;> omega

theorem nearH_bound {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 4*a+2 < n)
    (near : ∀ t∈ids, hor t=true → ∃ p∈cells t, p.2 ≤ (a:Int) ∨ (n:Int)-a-1 ≤ p.2) :
    (ids.filter hor).length ≤ 4*a+2 := by
  classical
  let H := ids.filter hor
  have nd : H.Nodup := F.nodup.filter _
  have chooseP (t : α) (ht : t∈H) : ∃ z∈cells t, z.1=(a:Int) := by
    have ht' := List.mem_filter.mp ht
    obtain ⟨l,w,hm⟩ := F.connected t ht'.1 _ (F.leftMem t ht'.1) _ (F.rightMem t ht'.1)
    have he := endsH F t ht'.1 ht'.2
    obtain ⟨z,hz,hx⟩ := xhit w (a:Int) he.1 (by omega)
    exact ⟨z,hm z hz,hx⟩
  let Ppick (t : α) : P := if ht:t∈H then Classical.choose (chooseP t ht) else (0,0)
  have Pgood (t : α) (ht : t∈H) : Ppick t∈cells t ∧ (Ppick t).1=(a:Int) := by
    simpa [Ppick,ht] using Classical.choose_spec (chooseP t ht)
  have outer (t : α) (ht : t∈H) :
      (Ppick t).2 ≤ (2*a:Int) ∨ (n:Int)-2*a-1 ≤ (Ppick t).2 := by
    have ht' := List.mem_filter.mp ht
    obtain ⟨p,hp,hside⟩ := near t ht'.1 ht'.2
    have h1 := F.spreadH t ht'.1 ht'.2 p hp (Ppick t) (Pgood t ht).1
    have h2 := F.spreadH t ht'.1 ht'.2 (Ppick t) (Pgood t ht).1 p hp
    omega
  let tag (t : α) : Nat :=
    (if (Ppick t).2 ≤ (2*a:Int) then (Ppick t).2 else (Ppick t).2-((n:Int)-4*a-2)).toNat
  apply inject_range_bound H nd (4*a+2) tag
  · intro t ht
    have h := outer t ht
    have hb := F.within t (List.mem_filter.mp ht).1 _ (Pgood t ht).1
    unfold inBoard at hb
    dsimp [tag]
    split <;> omega
  · intro t ht s hs hEq
    have htO := outer t ht
    have hsO := outer s hs
    have htb := F.within t (List.mem_filter.mp ht).1 _ (Pgood t ht).1
    have hsb := F.within s (List.mem_filter.mp hs).1 _ (Pgood s hs).1
    unfold inBoard at htb hsb
    have hy : (Ppick t).2=(Ppick s).2 := by
      dsimp [tag] at hEq
      split at hEq <;> split at hEq <;> omega
    have hx : (Ppick t).1=(Ppick s).1 := (Pgood t ht).2.trans (Pgood s hs).2.symm
    by_cases he : t=s
    · exact he
    · exact False.elim (F.disjoint t (List.mem_filter.mp ht).1 s (List.mem_filter.mp hs).1 he _ (Pgood t ht).1 _ (Pgood s hs).1 (Prod.ext hx hy))

end WidthLinear

namespace WidthLinear
open GridCrossing

theorem separator_bound {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 2*a+1 < n) (t0 : α) (ht0 : t0∈ids) (hv : hor t0=false)
    (insideC : ∀ p∈cells t0, (a:Int) ≤ p.1 ∧ p.1 ≤ (n:Int)-a-1) :
    (ids.filter hor).length ≤ a := by
  classical
  let A := F.left t0
  let B := F.right t0
  have hA := F.within t0 ht0 A (F.leftMem t0 ht0)
  have hB := F.within t0 ht0 B (F.rightMem t0 ht0)
  have hWidth := F.widthV t0 ht0 hv
  obtain ⟨l,w,hm⟩ := F.connected t0 ht0 A (F.leftMem t0 ht0) B (F.rightMem t0 ht0)
  obtain ⟨lower,wl,hLower⟩ := vertical_up A.1 0 A.2.toNat
  have hLA : (A.1,0+(A.2.toNat:Int))=A := by
    apply Prod.ext
    · rfl
    · unfold inBoard at hA;simp;omega
  rw [hLA] at wl
  obtain ⟨upper,wu,hUpper⟩ := vertical_up B.1 B.2 ((n:Int)-1-B.2).toNat
  have hUB : (B.1,B.2+(((n:Int)-1-B.2).toNat:Int))=(B.1,(n:Int)-1) := by
    apply Prod.ext
    · rfl
    · unfold inBoard at hB;simp;omega
  rw [hUB] at wu
  let bot : P := (A.1,0)
  let top : P := (B.1,(n:Int)-1)
  let sep := (lower++l)++upper
  have ws : Walk bot sep top := walk_append (walk_append wl w) wu
  have boundsSep : ∀ p∈bot::sep, (a:Int) ≤ p.1 ∧ p.1 ≤ (n:Int)-a-1 := by
    intro p hp
    have hca := insideC A (F.leftMem t0 ht0)
    have hcb := insideC B (F.rightMem t0 ht0)
    change p∈(A.1,0)::((lower++l)++upper) at hp
    simp only [List.mem_cons,List.mem_append] at hp
    rcases hp with he|hp|hp
    · subst p;exact hca
    · rcases hp with hp|hp
      · have h := hLower p (List.mem_cons_of_mem _ hp);omega
      · exact insideC p (hm p (List.mem_cons_of_mem _ hp))
    · have h := hUpper p (List.mem_cons_of_mem _ hp);omega
  let H := ids.filter hor
  have nd : H.Nodup := F.nodup.filter _
  have meet (t : α) (ht : t∈H) : ∃ p∈cells t, p∈bot::sep := by
    have ht' := List.mem_filter.mp ht
    obtain ⟨r,wr,hrm⟩ := F.connected t ht'.1 _ (F.leftMem t ht'.1) _ (F.rightMem t ht'.1)
    have hends := endsH F t ht'.1 ht'.2
    by_cases he : ∃ p∈cells t, p∈bot::sep
    · exact he
    · exfalso
      apply band_crossing (a:Int) ((n:Int)-a-1) wr ws hends.1 hends.2
      · intro p hp
        have b := F.within t ht'.1 p (hrm p hp)
        unfold inBoard at b
        change 0 ≤ p.2 ∧ p.2 ≤ (n:Int)-1
        exact ⟨b.2.2.1,by omega⟩
      · exact boundsSep
      · intro p hp q hq hpq
        exact he ⟨p,hrm p hp,hpq.symm ▸ hq⟩
  let pick (t : α) : P := if ht:t∈H then Classical.choose (meet t ht) else (0,0)
  have pickGood (t : α) (ht : t∈H) : pick t∈cells t ∧ pick t∈bot::sep := by
    simpa [pick,ht] using Classical.choose_spec (meet t ht)
  have outside (t : α) (ht : t∈H) :
      ((pick t).2 < A.2 ∧ (pick t).1=A.1) ∨ (B.2 < (pick t).2 ∧ (pick t).1=B.1) := by
    have ht' := List.mem_filter.mp ht
    have he : t≠t0 := by intro he;subst t;simp_all
    have hd : pick t∉cells t0 := by
      intro h
      exact F.disjoint t ht'.1 t0 ht0 he _ (pickGood t ht).1 _ h rfl
    have hp := (pickGood t ht).2
    change pick t∈(A.1,0)::((lower++l)++upper) at hp
    simp only [List.mem_cons,List.mem_append] at hp
    have hleft (p : P) (hp : p∈(A.1,0)::lower) (heq : p=pick t) :
        (pick t).2 < A.2 ∧ (pick t).1=A.1 := by
      subst p
      have h := hLower (pick t) hp
      have htop : (pick t).2 ≤ A.2 := by unfold inBoard at hA;simp at h;omega
      have hn : (pick t).2≠A.2 := by
        intro h2
        have heq' : pick t=A := Prod.ext h.1 h2
        exact hd (heq'.symm ▸ F.leftMem t0 ht0)
      exact ⟨by omega,h.1⟩
    rcases hp with hp|hp|hp
    · exact Or.inl (hleft (pick t) (List.mem_cons.mpr (Or.inl hp)) rfl)
    · rcases hp with hp|hp
      · exact Or.inl (hleft (pick t) (List.mem_cons_of_mem _ hp) rfl)
      · exact False.elim (hd (hm _ (List.mem_cons_of_mem _ hp)))
    · have h := hUpper (pick t) (List.mem_cons_of_mem _ hp)
      have hn : (pick t).2≠B.2 := by
        intro h2
        have heq' : pick t=B := Prod.ext h.1 h2
        exact hd (heq'.symm ▸ F.rightMem t0 ht0)
      exact Or.inr ⟨by omega,h.1⟩
  let tag (t : α) : Nat :=
    (if (pick t).2 < A.2 then (pick t).2 else (pick t).2-((n:Int)-a)).toNat
  apply inject_range_bound H nd a tag
  · intro t ht
    have h := outside t ht
    have hb := F.within t (List.mem_filter.mp ht).1 _ (pickGood t ht).1
    unfold inBoard at hA hB hb
    dsimp [tag]
    change B.2-A.2=(n:Int)-(a:Int)-1 at hWidth
    split <;> omega
  · intro t ht s hs hEq
    have tO := outside t ht
    have sO := outside s hs
    have tB := F.within t (List.mem_filter.mp ht).1 _ (pickGood t ht).1
    have sB := F.within s (List.mem_filter.mp hs).1 _ (pickGood s hs).1
    unfold inBoard at hA hB tB sB
    change B.2-A.2=(n:Int)-(a:Int)-1 at hWidth
    have hpEq : pick t=pick s := by
      rcases tO with ⟨tY,tX⟩|⟨tY,tX⟩ <;> rcases sO with ⟨sY,sX⟩|⟨sY,sX⟩
      · simp [tag,tY,sY] at hEq
        exact Prod.ext (by omega) (by omega)
      · have hsN : ¬(pick s).2 < A.2 := by omega
        simp [tag,tY,hsN] at hEq
        exfalso;omega
      · have htN : ¬(pick t).2 < A.2 := by omega
        simp [tag,htN,sY] at hEq
        exfalso;omega
      · have htN : ¬(pick t).2 < A.2 := by omega
        have hsN : ¬(pick s).2 < A.2 := by omega
        simp [tag,htN,hsN] at hEq
        exact Prod.ext (by omega) (by omega)
    by_cases he : t=s
    · exact he
    · exact False.elim (F.disjoint t (List.mem_filter.mp ht).1 s (List.mem_filter.mp hs).1 he _ (pickGood t ht).1 _ (pickGood s hs).1 hpEq)

theorem minority {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 8*a+4 < n) :
    (ids.filter hor).length ≤ a ∨ (ids.filter (fun t=> !(hor t))).length ≤ a := by
  classical
  by_cases hV : ∃ t∈ids, hor t=false ∧ ∀ p∈cells t, (a:Int) ≤ p.1 ∧ p.1 ≤ (n:Int)-a-1
  · obtain ⟨t,ht,h1,h2⟩ := hV
    exact Or.inl (separator_bound F (by omega) t ht h1 h2)
  by_cases hH : ∃ t∈ids, hor t=true ∧ ∀ p∈cells t, (a:Int) ≤ p.2 ∧ p.2 ≤ (n:Int)-a-1
  · obtain ⟨t,ht,h1,h2⟩ := hH
    have h := separator_bound (swapFamily F) (by omega) t ht (by simp [h1]) (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact h2 q hq)
    exact Or.inr h
  exfalso
  simp only [not_exists,not_and,Classical.not_forall] at hV hH
  have nearH : ∀ t∈ids, hor t=true → ∃ p∈cells t,p.2 ≤ (a:Int) ∨ (n:Int)-a-1 ≤ p.2 := by
    intro t ht hh
    obtain ⟨p,hp,hn⟩ := hH t ht hh
    exact ⟨p,hp,by omega⟩
  have nearV : ∀ t∈ids, hor t=false → ∃ p∈cells t,p.1 ≤ (a:Int) ∨ (n:Int)-a-1 ≤ p.1 := by
    intro t ht hh
    obtain ⟨p,hp,hn⟩ := hV t ht hh
    exact ⟨p,hp,by omega⟩
  have h1 := nearH_bound F (by omega) nearH
  have h2 := nearH_bound (swapFamily F) (by omega) (by
    intro t ht hh
    obtain ⟨p,hp,hb⟩ := nearV t ht (by simpa using hh)
    exact ⟨swapP p,List.mem_map.mpr ⟨p,hp,rfl⟩,hb⟩)
  have hc := count_orientations ids hor
  rw [F.count] at hc
  omega

end WidthLinear

namespace WidthLinear
open GridCrossing

theorem length_flatMap_const {α β : Type} (ls : List α) (f : α→List β) (k : Nat)
    (h : ∀ x∈ls, (f x).length=k) : (ls.flatMap f).length=ls.length*k := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h x (by simp),ih (fun t ht=>h t (by simp [ht]))]
    omega

def rect (start width height : Nat) : List P :=
  (List.range width).flatMap fun x : Nat => (List.range height).map fun y : Nat => ((start:Int)+(x:Int),(y:Int))

theorem rect_len (start width height : Nat) : (rect start width height).length = width*height := by
  unfold rect
  rw [length_flatMap_const _ _ height (by simp),List.length_range]

theorem rect_nd (start width height : Nat) : (rect start width height).Nodup := by
  unfold rect List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x hx
    exact map_nodup_inj (fun y : Nat => ((start+x:Int),(y:Int))) (List.range height) List.nodup_range
      (by intro t ht s hs he; have h := congrArg Prod.snd he;change (t:Int)=(s:Int) at h;omega)
  · apply List.Pairwise.imp (l:=List.range width) (R:=fun x y : Nat => x≠y) _ List.nodup_range
    intro x y hxy p hp q hq he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    have h := congrArg Prod.fst he
    change ((start:Int)+x)=((start:Int)+y) at h
    omega

theorem rect_mem (start width height : Nat) (p : P) :
    p∈rect start width height ↔ (start:Int) ≤ p.1 ∧ p.1 < (start:Int)+width ∧ 0 ≤ p.2 ∧ p.2 < (height:Int) := by
  unfold rect
  constructor
  · intro hp
    obtain ⟨x,hx,v⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    change (start:Int) ≤ (start:Int)+x ∧ (start:Int)+x < (start:Int)+width ∧ 0 ≤ (y:Int) ∧ (y:Int) < (height:Int)
    omega
  · rintro ⟨hx,hx',hy,hy'⟩
    let x := (p.1-start).toNat
    let y := p.2.toNat
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr (by dsimp [x];omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨y,List.mem_range.mpr (by dsimp [y];omega),?_⟩
    exact Prod.ext (by dsimp [x];omega) (by dsimp [y];omega)

def square (n : Nat) : List P := rect 0 n n

theorem square_mem (n : Nat) (p : P) : p∈square n ↔ inBoard n p := by
  unfold square inBoard
  rw [rect_mem]
  simp

theorem square_nd (n : Nat) : (square n).Nodup := rect_nd _ _ _
theorem square_len (n : Nat) : (square n).length=n*n := rect_len _ _ _

theorem horizontal_area {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 4*a < n)
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t,p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1) :
    n-4*a ≤ (ids.filter hor).length := by
  let S := rect (2*a) (n-4*a) n
  let H := ids.filter hor
  have hs : ∀ p∈S, p∈H.flatMap cells := by
    intro p hp
    have hp' := (rect_mem _ _ _ _).mp hp
    have hwidth : (n:Int)-4*a = ((n-4*a:Nat):Int) := by omega
    have hb : inBoard n p := by unfold inBoard;omega
    obtain ⟨t,ht,hm⟩ := F.cover p hb
    have hh : hor t=true := by
      cases he : hor t
      · have h := protected_col F near t ht he p hm;omega
      · rfl
    exact List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨ht,hh⟩,hm⟩
  have hc := nodup_subset_length S (H.flatMap cells) (rect_nd _ _ _) hs
  rw [length_flatMap_const _ _ n (fun t ht=>F.size t (List.mem_filter.mp ht).1)] at hc
  change (rect (2*a) (n-4*a) n).length ≤ H.length*n at hc
  rw [rect_len] at hc
  exact Nat.le_of_mul_le_mul_right hc (by omega)

theorem minorityV {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (ha : 0 < a) (large : 10*a+2 < n)
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t,p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1) :
    (ids.filter (fun t=> !(hor t))).length ≤ a := by
  have hh := horizontal_area F (by omega) near
  have h := minority F (by omega)
  rcases h with h|h
  · omega
  · exact h

end WidthLinear

namespace WidthLinear
open GridCrossing

structure Place where
  horiz : Bool
  flipLong : Bool
  flipTrans : Bool
  u : Int
  v : Int

def Place.lon (b : Int) (p : Place) (x : Int) : Int :=
  p.u + (if p.flipLong then b-1-x else x)
def Place.trans (p : Place) (y : Int) : Int :=
  p.v + (if p.flipTrans then -y else y)
def Place.act (b : Int) (p : Place) (c : P) : P :=
  if p.horiz then (p.lon b c.1,p.trans c.2) else (p.trans c.2,p.lon b c.1)
def Place.rotate (p : Place) : Place := {p with horiz := !p.horiz}

theorem Place.rotate_act (b : Int) (p : Place) (c : P) :
    p.rotate.act b c=swapP (p.act b c) := by
  rcases p with ⟨h,l,t,u,v⟩
  cases h <;> simp [Place.rotate,Place.act,swapP,Place.lon,Place.trans]

theorem Place.act_inj (b : Int) (p : Place) (c d : P) (h : p.act b c=p.act b d) : c=d := by
  rcases p with ⟨h0,l,t,u,v⟩
  cases h0 <;> cases l <;> cases t <;>
    simp [Place.act,Place.lon,Place.trans,Prod.mk.injEq] at h <;>
    exact Prod.ext (by omega) (by omega)

theorem marker_from_bottom {α : Type} {n a : Nat} {ids : List α} {cells : α→List P}
    {hor : α→Bool} (F : Family α n a ids cells hor) (large : 10*a+2 < n)
    (proto : List P) (place : α→Place)
    (ori : ∀ t∈ids, (place t).horiz=hor t)
    (offset : ∀ t∈ids, 0 ≤ (place t).u ∧ (place t).u ≤ (a:Int))
    (copies : ∀ t∈ids, (cells t).Perm (proto.map ((place t).act ((n:Int)-a))))
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1) :
    ∃ s r : Int, (2*a:Int)+1 ≤ s ∧ s ≤ (3*a:Int)+1 ∧
      ∀ x : Int, s ≤ x → x ≤ s+((n:Int)-6*a-2)-1 → (x,r)∈proto := by
  obtain ⟨t,ht,hh,hRun⟩ := bottom_run F (by omega) near
  let p := place t
  have ph : p.horiz=true := (ori t ht).trans hh
  have hU : 0 ≤ p.u ∧ p.u ≤ (a:Int) := offset t ht
  let s : Int := if p.flipLong then ((n:Int)-a)-1-(((n:Int)-3*a-2)-p.u)
                 else (3*a:Int)+1-p.u
  let r : Int := if p.flipTrans then p.v else -p.v
  refine ⟨s,r,?_,?_,?_⟩
  · dsimp [s]; split <;> omega
  · dsimp [s]; split <;> omega
  · intro x hxL hxR
    have hXL : (3*a:Int)+1 ≤ p.lon ((n:Int)-a) x := by
      unfold Place.lon
      dsimp [s] at hxL hxR
      split <;> simp_all <;> omega
    have hXR : p.lon ((n:Int)-a) x ≤ (n:Int)-3*a-2 := by
      unfold Place.lon
      dsimp [s] at hxL hxR
      split <;> simp_all <;> omega
    have hY : p.trans r=0 := by
      unfold Place.trans
      dsimp [r];split <;> simp_all <;> omega
    have hcell := hRun (p.lon ((n:Int)-a) x) hXL hXR
    have he : p.act ((n:Int)-a) (x,r)=(p.lon ((n:Int)-a) x,0) := by simp [Place.act,ph,hY]
    rw [←he] at hcell
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp ((copies t ht).mem_iff.mp hcell)
    have he' : q=(x,r) := Place.act_inj _ p _ _ heq
    simpa [he'] using hq

theorem common_long_preimage (n a : Nat) (large : 10*a+2 < n) (p : Place)
    (hU : 0 ≤ p.u ∧ p.u ≤ (a:Int))
    (s : Int) (hs1 : (2*a:Int)+1 ≤ s) (hs2 : s ≤ (3*a:Int)+1)
    (z : Int) (hz1 : (4*a:Int)+1 ≤ z) (hz2 : z ≤ (n:Int)-4*a-2) :
    ∃ x, s ≤ x ∧ x ≤ s+((n:Int)-6*a-2)-1 ∧ p.lon ((n:Int)-a) x=z := by
  let x : Int := if p.flipLong then ((n:Int)-a)-1-(z-p.u) else z-p.u
  refine ⟨x,?_,?_,?_⟩
  · dsimp [x];split <;> omega
  · dsimp [x];split <;> omega
  · cases h : p.flipLong <;> simp [Place.lon,x,h] <;> omega

theorem mark_cell {n a : Nat} (large : 10*a+2 < n)
    (p : Place) (hU : 0 ≤ p.u ∧ p.u ≤ (a:Int))
    (proto : List P) (s r : Int) (hs1 : (2*a:Int)+1 ≤ s) (hs2 : s ≤ (3*a:Int)+1)
    (mark : ∀ x : Int, s ≤ x → x ≤ s+((n:Int)-6*a-2)-1 → (x,r)∈proto)
    (z : Int) (hz1 : (4*a:Int)+1 ≤ z) (hz2 : z ≤ (n:Int)-4*a-2) :
    (if p.horiz then (z,p.trans r) else (p.trans r,z))∈proto.map (p.act ((n:Int)-a)) := by
  obtain ⟨x,hx1,hx2,hx⟩ := common_long_preimage n a large p hU s hs1 hs2 z hz1 hz2
  exact List.mem_map.mpr ⟨(x,r),mark x hx1 hx2,by simp [Place.act,hx]⟩

theorem forbidden_to_common (n a : Nat) (p : Place) (hU : 0 ≤ p.u ∧ p.u ≤ (a:Int))
    (x : Int) (hx1 : (4*a:Int)+1 ≤ x) (hx2 : x ≤ (n:Int)-5*a-2) :
    (4*a:Int)+1 ≤ p.lon ((n:Int)-a) x ∧ p.lon ((n:Int)-a) x ≤ (n:Int)-4*a-2 := by
  unfold Place.lon
  split <;> omega

theorem J_preimage (n a : Nat) (p : Place) (hU : 0 ≤ p.u ∧ p.u ≤ (a:Int))
    (x : Int) (hx1 : (5*a:Int)+1 ≤ p.lon ((n:Int)-a) x) (hx2 : p.lon ((n:Int)-a) x ≤ (n:Int)-5*a-2) :
    (4*a:Int)+1 ≤ x ∧ x ≤ (n:Int)-5*a-2 := by
  cases h : p.flipLong <;> simp [Place.lon,h] at hx1 hx2 <;> omega

end WidthLinear

namespace WidthLinear
open GridCrossing

def rows (n : Nat) : List Int := (List.range n).map (fun x : Nat => (x:Int))

theorem rows_nd (n : Nat) : (rows n).Nodup :=
  map_nodup_inj _ _ List.nodup_range (by intro t ht s hs he;omega)

theorem rows_mem (n : Nat) (y : Int) : y∈rows n ↔ 0 ≤ y ∧ y < (n:Int) := by
  unfold rows
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have h := List.mem_range.mp hx
    omega
  · intro h
    exact List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr (by omega),by omega⟩

theorem rows_len (n : Nat) : (rows n).length=n := by simp [rows]

def missing (n : Nat) (ha : List Int) : List Int :=
  (rows n).filter fun y => decide (y∉ha)

theorem missing_mem (n : Nat) (ha : List Int) (y : Int) :
    y∈missing n ha ↔ y∈rows n ∧ y∉ha := by simp [missing]

theorem missing_len (n : Nat) (ha : List Int) (hnd : ha.Nodup)
    (hb : ∀ y∈ha, y∈rows n) : (missing n ha).length+ha.length=n := by
  have hs : (missing n ha).Nodup := (rows_nd n).filter _
  have hBoth : (missing n ha++ha).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_append]
    exact ⟨hs,hnd,fun x hx y hy he => (missing_mem n ha x).mp hx |>.2 (he.symm ▸ hy)⟩
  have h1 := nodup_subset_length (missing n ha++ha) (rows n) hBoth (by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact ((missing_mem n ha y).mp h).1
    · exact hb y h)
  have h2 := nodup_subset_length (rows n) (missing n ha++ha) (rows_nd n) (by
    intro y hy
    by_cases h : y∈ha
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ ((missing_mem n ha y).mpr ⟨hy,h⟩))
  simp only [List.length_append,rows_len] at h1 h2
  omega

theorem mark_exists_H {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 10*a+2 < n) (proto : List P) (place : α→Place)
    (ori : ∀ t∈ids, (place t).horiz=hor t)
    (offset : ∀ t∈ids, 0 ≤ (place t).u ∧ (place t).u ≤ (a:Int))
    (copies : ∀ t∈ids, (cells t).Perm (proto.map ((place t).act ((n:Int)-a))))
    (s r : Int) (hs1 : (2*a:Int)+1 ≤ s) (hs2 : s ≤ (3*a:Int)+1)
    (mark : ∀ x : Int, s ≤ x → x ≤ s+((n:Int)-6*a-2)-1 → (x,r)∈proto)
    (t : α) (ht : t∈ids) (hh : hor t=true)
    (z : Int) (hz1 : (4*a:Int)+1 ≤ z) (hz2 : z ≤ (n:Int)-4*a-2) :
    (z,(place t).trans r)∈cells t := by
  have h := mark_cell large (place t) (offset t ht) proto s r hs1 hs2 mark z hz1 hz2
  rw [(ori t ht).trans hh] at h
  exact (copies t ht).mem_iff.mpr h

/-- Sharp mixed-orientation exclusion after geometry and congruent placement
transport. Every remaining copy is horizontal. -/
theorem all_horizontal {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (ha : 0 < a) (large : 10*a+2 < n)
    (proto : List P) (place : α→Place)
    (ori : ∀ t∈ids, (place t).horiz=hor t)
    (offset : ∀ t∈ids, 0 ≤ (place t).u ∧ (place t).u ≤ (a:Int))
    (copies : ∀ t∈ids, (cells t).Perm (proto.map ((place t).act ((n:Int)-a))))
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1)
    (s r : Int) (hs1 : (2*a:Int)+1 ≤ s) (hs2 : s ≤ (3*a:Int)+1)
    (mark : ∀ x : Int, s ≤ x → x ≤ s+((n:Int)-6*a-2)-1 → (x,r)∈proto) :
    ∀ t∈ids, hor t=true := by
  classical
  let H := ids.filter hor
  let V := ids.filter (fun t=> !(hor t))
  let anchor (t : α) := (place t).trans r
  let HA := H.map anchor
  have anchorCell (t : α) (ht : t∈H) (z : Int)
      (hz1 : (4*a:Int)+1 ≤ z) (hz2 : z ≤ (n:Int)-4*a-2) :
      (z,anchor t)∈cells t :=
    mark_exists_H F large proto place ori offset copies s r hs1 hs2 mark t
      (List.mem_filter.mp ht).1 (List.mem_filter.mp ht).2 z hz1 hz2
  have anchorInj (t : α) (ht : t∈H) (u : α) (hu : u∈H)
      (he : anchor t=anchor u) : t=u := by
    by_cases h : t=u
    · exact h
    · have htC := anchorCell t ht ((4*a:Int)+1) (by omega) (by omega)
      have huC := anchorCell u hu ((4*a:Int)+1) (by omega) (by omega)
      exact False.elim (F.disjoint t (List.mem_filter.mp ht).1 u (List.mem_filter.mp hu).1 h _ htC _ huC (Prod.ext rfl he))
  have ndH : H.Nodup := F.nodup.filter _
  have ndHA : HA.Nodup := map_nodup_inj anchor H ndH anchorInj
  have haRows : ∀ y∈HA,y∈rows n := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have hc := anchorCell t ht ((4*a:Int)+1) (by omega) (by omega)
    have hb := F.within t (List.mem_filter.mp ht).1 _ hc
    exact (rows_mem n _).mpr ⟨hb.2.2.1,hb.2.2.2⟩
  let S := missing n HA
  have sLen : S.length=V.length := by
    have h1 := missing_len n HA ndHA haRows
    have h2 := count_orientations ids hor
    rw [F.count] at h2
    change S.length+(H.map anchor).length=n at h1
    change H.length+V.length=n at h2
    simp only [List.length_map] at h1
    omega
  have manyH : n-4*a ≤ H.length := horizontal_area F (by omega) near
  have fewV : V.length ≤ a := minorityV F ha large near
  have noExtra (e : P) (he : e∈proto) (eo : e.2≠r)
      (ex1 : (4*a:Int)+1 ≤ e.1) (ex2 : e.1 ≤ (n:Int)-5*a-2) : False := by
    let target (t : α) := (place t).trans e.2
    have tgtMiss (t : α) (ht : t∈H) : target t∈S := by
      have ht' := List.mem_filter.mp ht
      have ph := (ori t ht'.1).trans ht'.2
      have hIm : ((place t).lon ((n:Int)-a) e.1,target t)∈cells t := by
        have h : (place t).act ((n:Int)-a) e ∈ proto.map ((place t).act ((n:Int)-a)) := List.mem_map.mpr ⟨e,he,rfl⟩
        exact (copies t ht'.1).mem_iff.mpr (by simpa [Place.act,ph,target] using h)
      have hbox := F.within t ht'.1 _ hIm
      have hC := forbidden_to_common n a (place t) (offset t ht'.1) e.1 ex1 ex2
      apply (missing_mem n HA _).mpr
      refine ⟨(rows_mem n _).mpr ⟨hbox.2.2.1,hbox.2.2.2⟩,?_⟩
      intro h
      obtain ⟨u,hu,heq⟩ := List.mem_map.mp h
      have huC := anchorCell u hu ((place t).lon ((n:Int)-a) e.1) hC.1 hC.2
      have hne : t≠u := by
        intro hEq
        subst u
        dsimp [anchor,target,Place.trans] at heq
        split at heq <;> omega
      exact F.disjoint t ht'.1 u (List.mem_filter.mp hu).1 hne _ hIm _ huC (Prod.ext rfl heq.symm)
    let tag (t : α) : Bool×Int := ((place t).flipTrans,target t)
    have tagInj (t : α) (ht : t∈H) (u : α) (hu : u∈H)
        (h : tag t=tag u) : t=u := by
      have hh1 := congrArg Prod.fst h
      have hh2 := congrArg Prod.snd h
      change (place t).flipTrans=(place u).flipTrans at hh1
      change target t=target u at hh2
      apply anchorInj t ht u hu
      dsimp [target,anchor,Place.trans] at hh2 ⊢
      rw [hh1] at hh2 ⊢
      split at hh2 <;> split <;> omega
    let tgtList : List (Bool×Int) := S.flatMap fun y=>[(false,y),(true,y)]
    have ndTags := map_nodup_inj tag H ndH tagInj
    have tagsSub : ∀ z∈H.map tag,z∈tgtList := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      apply List.mem_flatMap.mpr
      refine ⟨target t,tgtMiss t ht,?_⟩
      cases h : (place t).flipTrans <;> simp [tag,h]
    have hlen := nodup_subset_length (H.map tag) tgtList ndTags tagsSub
    change (H.map tag).length ≤ (S.flatMap (fun y=>[(false,y),(true,y)])).length at hlen
    rw [List.length_map,length_flatMap_const _ _ 2 (by simp),sLen] at hlen
    omega
  have hS0 : S=[] := by
    cases hS : S with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hyS : y∈S := by rw [hS];simp
      have hy := (missing_mem n HA y).mp hyS
      have yB := (rows_mem n y).mp hy.1
      let x : Int := (5*a:Int)+1
      obtain ⟨t,ht,hc⟩ := F.cover (x,y) (by unfold inBoard;dsimp [x];omega)
      have hh : hor t=true := by
        cases h : hor t
        · have hP := protected_col F near t ht h _ hc
          dsimp [x] at hP
          omega
        · rfl
      have htH : t∈H := List.mem_filter.mpr ⟨ht,hh⟩
      have ph := (ori t ht).trans hh
      obtain ⟨e,he,hEq⟩ := List.mem_map.mp ((copies t ht).mem_iff.mp hc)
      have hX : (place t).lon ((n:Int)-a) e.1=x := by simpa [Place.act,ph] using congrArg Prod.fst hEq
      have hY : (place t).trans e.2=y := by simpa [Place.act,ph] using congrArg Prod.snd hEq
      have eo : e.2≠r := by
        intro er
        rw [er] at hY
        exact hy.2 (List.mem_map.mpr ⟨t,htH,hY⟩)
      have hI := J_preimage n a (place t) (offset t ht) e.1 (by rw [hX] <;> dsimp [x] <;> omega) (by rw [hX] <;> dsimp [x] <;> omega)
      exact noExtra e he eo hI.1 hI.2
  have hV0 : V.length=0 := by rw [hS0] at sLen;exact sLen.symm
  intro t ht
  cases hh : hor t
  · have htV : t∈V := List.mem_filter.mpr ⟨ht,by simp [hh]⟩
    have hpos := List.length_pos_of_mem htV
    omega
  · rfl

end WidthLinear

namespace WidthLinear
open GridCrossing

def isum {α : Type} (f : α→Int) : List α→Int
  | [] => 0
  | x::xs => f x+isum f xs

theorem isum_append {α : Type} (f : α→Int) (l r : List α) :
    isum f (l++r)=isum f l+isum f r := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum,ih,Int.add_assoc]

theorem isum_map {α β : Type} (f : β→Int) (g : α→β) (l : List α) :
    isum f (l.map g)=isum (fun x=>f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [isum,ih]

theorem isum_flatMap {α β : Type} (f : β→Int) (g : α→List β) (l : List α) :
    isum f (l.flatMap g)=isum (fun x=>isum f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [isum,isum_append,ih]

theorem isum_perm {α : Type} (f : α→Int) {l r : List α} (h : l.Perm r) :
    isum f l=isum f r := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [isum,ih]
  | swap x y l => simp [isum,Int.add_assoc,Int.add_comm,Int.add_left_comm]
  | trans h g ih ig => exact ih.trans ig

theorem isum_congr {α : Type} (f g : α→Int) (l : List α)
    (h : ∀ x∈l, f x=g x) : isum f l=isum g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [isum]
    rw [h x (by simp),ih (fun y hy=>h y (by simp [hy]))]

theorem isum_add {α : Type} (f g : α→Int) (l : List α) :
    isum (fun x=>f x+g x) l=isum f l+isum g l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [isum,ih,Int.add_assoc,Int.add_comm,Int.add_left_comm]

theorem isum_mul {α : Type} (k : Int) (f : α→Int) (l : List α) :
    isum (fun x=>k*f x) l=k*isum f l := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum,ih,Int.mul_add]

theorem isum_const {α : Type} (k : Int) (l : List α) :
    isum (fun _=>k) l=k*(l.length:Int) := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum,ih,Int.mul_add,Int.add_comm]

theorem isum_nonneg {α : Type} (f : α→Int) (l : List α)
    (h : ∀x∈l,0 ≤ f x) : 0 ≤ isum f l := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy=>h y (by simp [hy]))
    simp [isum];omega

theorem isum_pos {α : Type} (f : α→Int) (l : List α)
    (h : ∀x∈l,0 ≤ f x) (hp : ∃x∈l,0 < f x) : 0 < isum f l := by
  induction l with
  | nil => simp at hp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hn : ∀y∈xs,0 ≤ f y := fun y hy=>h y (by simp [hy])
    obtain ⟨y,hy,hpos⟩ := hp
    rcases List.mem_cons.mp hy with rfl|hy
    · have hh := isum_nonneg f xs hn
      simp [isum];omega
    · have hh := ih hn ⟨y,hy,hpos⟩
      simp [isum];omega

theorem count_nodup_indicator {α : Type} [DecidableEq α] (ls : List α)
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

theorem nodup_mem_perm {α : Type} [DecidableEq α] (ls rs : List α)
    (hl : ls.Nodup) (hr : rs.Nodup) (hm : ∀ x, x∈ls ↔ x∈rs) : ls.Perm rs := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_nodup_indicator ls hl x,count_nodup_indicator rs hr x]
  simp [hm]

theorem sign_parity {α : Type} (s : α→Bool) (ls : List α) :
    isum (fun t=>if s t then (-1:Int) else 1) ls % 2 = (ls.length:Int)%2 := by
  induction ls with
  | nil => rfl
  | cons t ts ih =>
    cases h:s t <;> simp [isum,h] <;> omega

theorem square_moment (n : Nat) :
    isum Prod.snd (square n) = (n:Int)*isum id (rows n) := by
  unfold square rect
  rw [isum_flatMap]
  have he : (fun x : Nat => isum Prod.snd ((List.range n).map fun y : Nat => ((0:Int)+x,(y:Int)))) =
      (fun _ : Nat => isum id (rows n)) := by
    funext x
    rw [isum_map]
    unfold rows
    rw [isum_map]
    rfl
  simp only [Int.ofNat_zero]
  rw [he,isum_const,List.length_range,Int.mul_comm]

theorem all_parallel_no {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (large : 10*a+2 < n) (odd : n%2=1)
    (partition : (ids.flatMap cells).Perm (square n))
    (proto : List P) (protoSize : proto.length=n)
    (nonflat : ∃ c∈proto, ∃ d∈proto, c.2≠d.2)
    (place : α→Place)
    (ori : ∀ t∈ids, (place t).horiz=hor t)
    (offset : ∀ t∈ids, 0 ≤ (place t).u ∧ (place t).u ≤ (a:Int))
    (copies : ∀ t∈ids, (cells t).Perm (proto.map ((place t).act ((n:Int)-a))))
    (allH : ∀ t∈ids, hor t=true)
    (s r : Int) (hs1 : (2*a:Int)+1 ≤ s) (hs2 : s ≤ (3*a:Int)+1)
    (mark : ∀ x : Int, s ≤ x → x ≤ s+((n:Int)-6*a-2)-1 → (x,r)∈proto) : False := by
  classical
  let anchor (t : α) := (place t).trans r
  let sg (t : α) : Int := if (place t).flipTrans then -1 else 1
  let M := isum (fun e : P=>e.2-r) proto
  have anchorCell (t : α) (ht : t∈ids) :
      ((4*a:Int)+1,anchor t)∈cells t :=
    mark_exists_H F large proto place ori offset copies s r hs1 hs2 mark t ht (allH t ht) _ (by omega) (by omega)
  have anchorInj (t : α) (ht : t∈ids) (u : α) (hu : u∈ids)
      (he : anchor t=anchor u) : t=u := by
    by_cases h : t=u
    · exact h
    · exact False.elim (F.disjoint t ht u hu h _ (anchorCell t ht) _ (anchorCell u hu) (Prod.ext rfl he))
  let anchors := ids.map anchor
  have ancND : anchors.Nodup := map_nodup_inj anchor ids F.nodup anchorInj
  have ancRows : ∀ y∈anchors,y∈rows n := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have hb := F.within t ht _ (anchorCell t ht)
    exact (rows_mem n _).mpr ⟨hb.2.2.1,hb.2.2.2⟩
  have rowsAnc : ∀ y∈rows n,y∈anchors := by
    intro y hy
    by_cases he : y∈anchors
    · exact he
    · have nd : (y::anchors).Nodup := List.nodup_cons.mpr ⟨he,ancND⟩
      have hs : ∀ z∈y::anchors,z∈rows n := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hy
        · exact ancRows z hz
      have h := nodup_subset_length (y::anchors) (rows n) nd hs
      change (ids.map anchor).length+1 ≤ (rows n).length at h
      rw [List.length_map,F.count,rows_len] at h
      omega
  have ancPerm := nodup_mem_perm anchors (rows n) ancND (rows_nd n)
    (fun y=>⟨ancRows y,rowsAnc y⟩)
  obtain ⟨t0,ht0,h0⟩ := List.mem_map.mp (rowsAnc 0 ((rows_mem n 0).mpr ⟨by omega,by omega⟩))
  have off : ∃ e∈proto,e.2≠r := by
    obtain ⟨c,hc,d,hd,he⟩ := nonflat
    by_cases h : c.2=r
    · exact ⟨d,hd,by omega⟩
    · exact ⟨c,hc,h⟩
  have Mne : M≠0 := by
    have eBounds : ∀ e∈proto, 0 ≤ (place t0).trans e.2 := by
      intro e he
      have him : (place t0).act ((n:Int)-a) e∈cells t0 :=
        (copies t0 ht0).mem_iff.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
      have hb := F.within t0 ht0 _ him
      have ph := (ori t0 ht0).trans (allH t0 ht0)
      simpa [Place.act,ph] using hb.2.2.1
    have ha0 : (place t0).trans r=0 := h0
    cases he : (place t0).flipTrans
    · have hnon : ∀ e∈proto, 0 ≤ e.2-r := by
        intro e hm
        have h := eBounds e hm
        simp [Place.trans,he] at h ha0
        omega
      obtain ⟨e,he',hn⟩ := off
      have hpos : ∃ e∈proto, 0 < e.2-r := ⟨e,he',by have h:=hnon e he';omega⟩
      have hh := isum_pos (fun e : P=>e.2-r) proto hnon hpos
      exact fun h => by change isum (fun e : P=>e.2-r) proto=0 at h;omega
    · have hnon : ∀ e∈proto, 0 ≤ (-1:Int)*(e.2-r) := by
        intro e hm
        have h := eBounds e hm
        simp [Place.trans,he] at h ha0
        omega
      obtain ⟨e,he',hn⟩ := off
      have hpos : ∃ e∈proto, 0 < (-1:Int)*(e.2-r) := ⟨e,he',by have h:=hnon e he';omega⟩
      have hh := isum_pos (fun e : P=>(-1:Int)*(e.2-r)) proto hnon hpos
      rw [isum_mul] at hh
      exact fun h => by change isum (fun e : P=>e.2-r) proto=0 at h;omega
  have tileMoment (t : α) (ht : t∈ids) :
      isum Prod.snd (cells t)=sg t*M+(n:Int)*anchor t := by
    rw [isum_perm Prod.snd (copies t ht),isum_map]
    have ph := (ori t ht).trans (allH t ht)
    have he : (fun e : P => ((place t).act ((n:Int)-a) e).2) =
        (fun e : P=>sg t*(e.2-r)+anchor t) := by
      funext e
      cases h:(place t).flipTrans <;> simp [Place.act,ph,sg,anchor,Place.trans,h] <;> omega
    rw [he,isum_add,isum_mul,isum_const,protoSize,Int.mul_comm (anchor t)]
  have hsum := isum_congr (fun t=>isum Prod.snd (cells t))
      (fun t=>sg t*M+(n:Int)*anchor t) ids tileMoment
  rw [←isum_flatMap,isum_perm Prod.snd partition,square_moment] at hsum
  rw [isum_add,isum_mul] at hsum
  have hfactor : isum (fun t=>sg t*M) ids=M*isum sg ids := by
    simp only [Int.mul_comm (sg _) M]
    rw [isum_mul]
  have hAnc : isum anchor ids=isum id (rows n) := by
    calc
      isum anchor ids = isum id (ids.map anchor) := by rw [isum_map]; rfl
      _ = _ := isum_perm id ancPerm
  rw [hfactor,hAnc] at hsum
  have hz : M*isum sg ids=0 := by omega
  have hsign := (Int.mul_eq_zero.mp hz).resolve_left Mne
  have hpar := sign_parity (fun t=> (place t).flipTrans) ids
  change isum sg ids % 2 = (ids.length:Int)%2 at hpar
  rw [hsign,F.count] at hpar
  omega

end WidthLinear

namespace WidthLinear
open GridCrossing

theorem square_swapped (n : Nat) : ((square n).map swapP).Perm (square n) := by
  have hnd := map_nodup_inj swapP (square n) (square_nd n) (by
    intro p hp q hq he
    simpa only [swap_invol] using congrArg swapP he)
  apply nodup_mem_perm _ _ hnd (square_nd n)
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (square_mem n _).mpr ((board_swap n q).mpr ((square_mem n q).mp hq))
  · intro hp
    exact List.mem_map.mpr ⟨swapP p,(square_mem n _).mpr ((board_swap n p).mpr ((square_mem n p).mp hp)),swap_invol p⟩

theorem no_width_nearV {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (ha : 0 < a) (large : 10*a+2 < n) (odd : n%2=1)
    (partition : (ids.flatMap cells).Perm (square n))
    (proto : List P) (protoSize : proto.length=n)
    (nonflat : ∃ c∈proto, ∃ d∈proto, c.2≠d.2)
    (place : α→Place)
    (ori : ∀ t∈ids, (place t).horiz=hor t)
    (offset : ∀ t∈ids, 0 ≤ (place t).u ∧ (place t).u ≤ (a:Int))
    (copies : ∀ t∈ids, (cells t).Perm (proto.map ((place t).act ((n:Int)-a))))
    (near : ∀ t∈ids, hor t=false → ∃ p∈cells t, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1) : False := by
  obtain ⟨s,r,hs1,hs2,mark⟩ := marker_from_bottom F large proto place ori offset copies near
  have hH := all_horizontal F ha large proto place ori offset copies near s r hs1 hs2 mark
  exact all_parallel_no F large odd partition proto protoSize nonflat place ori offset copies hH s r hs1 hs2 mark

theorem no_width_family {α : Type} {n a ids cells hor}
    (F : Family α n a ids cells hor) (ha : 0 < a) (large : 10*a+2 < n) (odd : n%2=1)
    (partition : (ids.flatMap cells).Perm (square n))
    (proto : List P) (protoSize : proto.length=n)
    (nonflat : ∃ c∈proto, ∃ d∈proto, c.2≠d.2)
    (place : α→Place)
    (ori : ∀ t∈ids, (place t).horiz=hor t)
    (offset : ∀ t∈ids, 0 ≤ (place t).u ∧ (place t).u ≤ (a:Int))
    (copies : ∀ t∈ids, (cells t).Perm (proto.map ((place t).act ((n:Int)-a)))) : False := by
  rcases either_near F with hV|hH
  · exact no_width_nearV F ha large odd partition proto protoSize nonflat place ori offset copies hV
  · let F' := swapFamily F
    let p' := fun t => (place t).rotate
    have part' : (ids.flatMap fun t=>(cells t).map swapP).Perm (square n) := by
      have h := (partition.map swapP).trans (square_swapped n)
      simpa [List.map_flatMap] using h
    have ori' : ∀ t∈ids, (p' t).horiz= !(hor t) := by
      intro t ht
      simp [p',Place.rotate,ori t ht]
    have offset' : ∀ t∈ids, 0 ≤ (p' t).u ∧ (p' t).u ≤ (a:Int) := offset
    have copies' : ∀ t∈ids, ((cells t).map swapP).Perm (proto.map ((p' t).act ((n:Int)-a))) := by
      intro t ht
      have h := (copies t ht).map swapP
      rw [List.map_map] at h
      have heq : (p' t).act ((n:Int)-a) = (fun x=>swapP ((place t).act ((n:Int)-a) x)) := by
        funext x; exact Place.rotate_act _ _ _
      rw [heq]
      simpa [Function.comp_def] using h
    have near' : ∀ t∈ids, (!(hor t))=false → ∃ p∈(cells t).map swapP, p.1 < (a:Int) ∨ (n:Int)-a ≤ p.1 := by
      intro t ht hh
      obtain ⟨p,hp,hc⟩ := hH t ht (by simpa using hh)
      exact ⟨swapP p,List.mem_map.mpr ⟨p,hp,rfl⟩,hc⟩
    exact no_width_nearV F' ha large odd part' proto protoSize nonflat p' ori' offset' copies' near'

end WidthLinear

namespace WidthLinear
open GridCrossing

def Connected (l : List P) : Prop :=
  ∀ p∈l, ∀ q∈l, ∃ path, Walk p path q ∧ ∀ z∈p::path, z∈l

theorem walk_ycross {p l q} (w : Walk p l q) (y : Int)
    (hp : p.2 ≤ y) (hq : y < q.2) :
    ∃ u∈p::l, ∃ v∈p::l, u.2=y ∧ v.2=y+1 ∧ u.1=v.1 := by
  induction w with
  | nil p => omega
  | @cons p r q l adj w ih =>
    by_cases hr : r.2 ≤ y
    · obtain ⟨u,hu,v,hv,he1,he2,he3⟩ := ih hr hq
      exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,he1,he2,he3⟩
    · have h1 : p.2=y := by unfold Adj at adj;omega
      have h2 : r.2=y+1 := by unfold Adj at adj;omega
      have h3 : p.1=r.1 := by
        rcases adj with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
        · exfalso; omega
        · exfalso; omega
        · exact hx
        · exact hx
      exact ⟨p,by simp,r,by simp,h1,h2,h3⟩

theorem column_max (l : List P) (x : Int)
    (h : ∃ c∈l,c.1=x) : ∃ c∈l,c.1=x ∧ ∀ e∈l,e.1=x→e.2 ≤ c.2 := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ht : ∃ c∈l,c.1=x
    · obtain ⟨c,hc,hcx,hmax⟩ := ih ht
      by_cases ha : a.1=x ∧ c.2 < a.2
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

def hasAbove (s : List P) (c : P) : Bool := decide ((c.1,c.2+1)∈s)

theorem connected_spread (proto : List P) (n a : Nat) (size : proto.length=n)
    (conn : Connected proto)
    (columns : ∀ x < n-a, ∃ c∈proto,c.1=(x:Int))
    (p q : P) (hp : p∈proto) (hq : q∈proto) :
    p.2 ≤ q.2+(a:Int) := by
  let tops := proto.filter (fun c=> !(hasAbove proto c))
  let others := proto.filter (hasAbove proto)
  have ht : n-a ≤ tops.length := by
    let tx := tops.map fun c=>c.1.toNat
    have hcov : ∀ x∈List.range (n-a),x∈tx := by
      intro x hx
      obtain ⟨c,hc,hcx,hmax⟩ := column_max proto (x:Int) (columns x (List.mem_range.mp hx))
      have hn : (c.1,c.2+1)∉proto := by
        intro hh
        have h := hmax (c.1,c.2+1) hh hcx
        simp at h <;> omega
      have hm : c∈tops := List.mem_filter.mpr ⟨hc,by simp [hasAbove,hn]⟩
      exact List.mem_map.mpr ⟨c,hm,by omega⟩
    have hl := nodup_subset_length (List.range (n-a)) tx List.nodup_range hcov
    simpa [tx] using hl
  have hsum := count_orientations proto (hasAbove proto)
  change others.length+tops.length=proto.length at hsum
  rw [size] at hsum
  by_cases h : p.2 ≤ q.2
  · omega
  · let D := (p.2-q.2).toNat
    let oy := others.map fun c=>(c.2-q.2).toNat
    have hcov : ∀ j∈List.range D,j∈oy := by
      intro j hj
      have hj' := List.mem_range.mp hj
      obtain ⟨l,w,hm⟩ := conn q hq p hp
      obtain ⟨u,hu,v,hv,hy,hy',hX⟩ := walk_ycross w (q.2+j) (by omega) (by dsimp [D] at hj';omega)
      have hV : (u.1,u.2+1)=v := Prod.ext hX (by omega)
      have hM : u∈others := List.mem_filter.mpr ⟨hm u hu,by simp [hasAbove,hV,hm v hv]⟩
      exact List.mem_map.mpr ⟨u,hM,by omega⟩
    have hlen := nodup_subset_length (List.range D) oy List.nodup_range hcov
    have ho : D ≤ others.length := by simpa [oy] using hlen
    dsimp [D] at ho
    omega

theorem nonflat_of_width (proto : List P) (n a : Nat)
    (ha : 0 < a) (ha0 : a < n) (size : proto.length=n) (nd : proto.Nodup)
    (bound : ∀ p∈proto,0 ≤ p.1 ∧ p.1 < (n:Int)-a) :
    ∃ p∈proto, ∃ q∈proto,p.2≠q.2 := by
  classical
  by_cases he : ∃ p∈proto, ∃ q∈proto,p.2≠q.2
  · exact he
  · exfalso
    have flat : ∀ p∈proto, ∀ q∈proto,p.2=q.2 := by simpa only [not_exists,not_and,Classical.not_not] using he
    have hl := inject_range_bound proto nd (n-a) (fun p=>p.1.toNat)
      (by intro p hp;change p.1.toNat < n-a;have h := bound p hp;omega)
      (by intro p hp q hq he
          have h1 := bound p hp
          have h2 := bound q hq
          change p.1.toNat=q.1.toNat at he
          exact Prod.ext (by omega) (flat p hp q hq))
    omega

end WidthLinear

namespace WidthLinear
open GridCrossing

theorem Place.act_adj (b : Int) (p : Place) (c d : P) (h : Adj c d) :
    Adj (p.act b c) (p.act b d) := by
  rcases p with ⟨ph,pl,pt,u,v⟩
  unfold Adj at h
  cases ph <;> cases pl <;> cases pt <;>
    simp [Place.act,Place.lon,Place.trans,Adj] <;> omega

theorem Place.walk_act (b : Int) (p : Place) {c l d} (w : Walk c l d) :
    Walk (p.act b c) (l.map (p.act b)) (p.act b d) := by
  induction w with
  | nil c => exact Walk.nil _
  | cons adj w ih => exact Walk.cons (Place.act_adj b p _ _ adj) ih

theorem disjoint_list_eq {α β : Type} (ls : List α) (f : α→List β)
    (h : ls.Pairwise fun t s => ∀ p∈f t, ∀ q∈f s, p≠q) :
    ∀ t∈ls, ∀ s∈ls, ∀ p∈f t, p∈f s → t=s := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have h' := List.pairwise_cons.mp h
    intro t ht s hs p hp hq
    rcases List.mem_cons.mp ht with ht|ht
    · subst t
      rcases List.mem_cons.mp hs with hs|hs
      · exact hs.symm
      · exact False.elim (h'.1 s hs p hp p hq rfl)
    · rcases List.mem_cons.mp hs with hs|hs
      · subst s
        exact False.elim (h'.1 t ht p hq p hp rfl)
      · exact ih h'.2 t ht s hs p hp hq

/-- Fully explicit arbitrary-width exclusion for list-coordinate D4 tilings.
The prototype is normalized only in the longitudinal direction. Its
transverse height, row shape, holes and endpoint occupancy are unrestricted.
No abstract geometry hypotheses remain. -/
theorem no_width_partition (n a : Nat) (ha : 0 < a)
    (large : 10*a+2 < n) (odd : n%2=1)
    (proto : List P) (size : proto.length=n) (nd : proto.Nodup) (conn : Connected proto)
    (pL pR : P) (hL : pL∈proto) (hR : pR∈proto)
    (hxL : pL.1=0) (hxR : pR.1=(n:Int)-a-1)
    (bound : ∀ p∈proto,0 ≤ p.1 ∧ p.1 < (n:Int)-a)
    (places : List Place)
    (partition : (places.flatMap fun t=>proto.map (t.act ((n:Int)-a))).Perm (square n)) : False := by
  let cells (t : Place) := proto.map (t.act ((n:Int)-a))
  let hor := Place.horiz
  have part : (places.flatMap cells).Perm (square n) := partition
  have hnd : (places.flatMap cells).Nodup := part.nodup_iff.mpr (square_nd n)
  have disj := (List.pairwise_flatMap.mp hnd).2
  have idsND : places.Nodup := by
    apply List.Pairwise.imp (l:=places) (R:=fun t s=>∀ p∈cells t,∀q∈cells s,p≠q) _ disj
    intro t s hts he
    subst s
    have hm : t.act ((n:Int)-a) pL∈cells t := List.mem_map.mpr ⟨pL,hL,rfl⟩
    exact hts _ hm _ hm rfl
  have cellSize (t : Place) : (cells t).length=n := by simp [cells,size]
  have num : places.length=n := by
    have h := part.length_eq
    rw [length_flatMap_const _ _ n (fun t _=>cellSize t),square_len] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  have allBoard (t : Place) (ht : t∈places) (p : P) (hp : p∈cells t) : inBoard n p :=
    (square_mem n p).mp (part.mem_iff.mp (List.mem_flatMap.mpr ⟨t,ht,hp⟩))
  have columns : ∀ x < n-a, ∃ c∈proto,c.1=(x:Int) := by
    intro x hx
    obtain ⟨l,w,hm⟩ := conn pL hL pR hR
    obtain ⟨z,hz,he⟩ := xhit w (x:Int) (by omega) (by omega)
    exact ⟨z,hm z hz,he⟩
  have spread : ∀ p∈proto, ∀ q∈proto, p.2 ≤ q.2+(a:Int) :=
    fun p hp q hq => connected_spread proto n a size conn columns p q hp hq
  have nonflat := nonflat_of_width proto n a ha (by omega) size nd bound
  let left (t : Place) := t.act ((n:Int)-a) (if t.flipLong then pR else pL)
  let right (t : Place) := t.act ((n:Int)-a) (if t.flipLong then pL else pR)
  have leftM (t : Place) : left t∈cells t := by
    apply List.mem_map.mpr
    refine ⟨if t.flipLong then pR else pL,?_,rfl⟩
    split <;> assumption
  have rightM (t : Place) : right t∈cells t := by
    apply List.mem_map.mpr
    refine ⟨if t.flipLong then pL else pR,?_,rfl⟩
    split <;> assumption
  have leftLonH (t : Place) (hh : t.horiz=true) : (left t).1=t.u := by
    dsimp [left]
    cases h : t.flipLong <;> simp [Place.act,Place.lon,hh,h,hxL,hxR] <;> omega
  have rightLonH (t : Place) (hh : t.horiz=true) :
      (right t).1=t.u+((n:Int)-a)-1 := by
    dsimp [right]
    cases h : t.flipLong <;> simp [Place.act,Place.lon,hh,h,hxL,hxR] <;> omega
  have leftLonV (t : Place) (hh : t.horiz=false) : (left t).2=t.u := by
    dsimp [left]
    cases h : t.flipLong <;> simp [Place.act,Place.lon,hh,h,hxL,hxR] <;> omega
  have rightLonV (t : Place) (hh : t.horiz=false) :
      (right t).2=t.u+((n:Int)-a)-1 := by
    dsimp [right]
    cases h : t.flipLong <;> simp [Place.act,Place.lon,hh,h,hxL,hxR] <;> omega
  have F : Family Place n a places cells hor := {
    left := left
    right := right
    size := fun t _=>cellSize t
    count := num
    nodup := idsND
    within := allBoard
    cover := by
      intro p hp
      exact List.mem_flatMap.mp (part.mem_iff.mpr ((square_mem n p).mpr hp))
    disjoint := by
      intro t ht s hs hne p hp q hq he
      subst q
      exact hne (disjoint_list_eq places cells disj t ht s hs p hp hq)
    connected := by
      intro t ht p hp q hq
      obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
      obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
      obtain ⟨l,w,hm⟩ := conn p0 hp0 q0 hq0
      refine ⟨l.map (t.act ((n:Int)-a)),Place.walk_act _ _ w,?_⟩
      intro z hz
      rw [←List.map_cons] at hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact List.mem_map.mpr ⟨v,hm v hv,rfl⟩
    leftMem := fun t _=>leftM t
    rightMem := fun t _=>rightM t
    widthH := by intro t ht hh;rw [leftLonH t hh,rightLonH t hh];omega
    widthV := by intro t ht hh;rw [leftLonV t hh,rightLonV t hh];omega
    spreadH := by
      intro t ht hh p hp q hq
      obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
      obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
      have h1 := spread p0 hp0 q0 hq0
      have h2 := spread q0 hq0 p0 hp0
      cases h : t.flipTrans <;> simp [hor,Place.act,hh,Place.trans,h] <;> omega
    spreadV := by
      intro t ht hh p hp q hq
      obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp hp
      obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
      have h1 := spread p0 hp0 q0 hq0
      have h2 := spread q0 hq0 p0 hp0
      cases h : t.flipTrans <;> simp [hor,Place.act,hh,Place.trans,h] <;> omega
  }
  have off (t : Place) (ht : t∈places) : 0 ≤ t.u ∧ t.u ≤ (a:Int) := by
    have h1 := allBoard t ht _ (leftM t)
    have h2 := allBoard t ht _ (rightM t)
    unfold inBoard at h1 h2
    cases he : t.horiz
    · have h3 := leftLonV t he
      have h4 := rightLonV t he
      omega
    · have h3 := leftLonH t he
      have h4 := rightLonH t he
      omega
  exact no_width_family F ha large odd part proto size nonflat id (fun t _=>rfl) off (fun t _=>List.Perm.refl _)

end WidthLinear


namespace WidthLinearLTS
open OMA.S_mo_487157
open WidthLinear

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
    WidthLinear.inBoard p (orient b c) ↔
    (0 ≤ c.1 ∧ c.1 < (p : Int) ∧ 0 ≤ c.2 ∧ c.2 < (p : Int)) := by
  cases b <;> simp [orient,WidthLinear.inBoard] <;> omega

private theorem normal_adj (b : Bool) (m : Int) (x y : Cell)
    (h : |x.1-y.1| + |x.2-y.2| = 1) : GridCrossing.Adj (normal b m x) (normal b m y) := by
  by_cases hx : 0 ≤ x.1-y.1 <;> by_cases hy : 0 ≤ x.2-y.2
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    cases b <;> simp [GridCrossing.Adj, normal, orient] <;> omega
  · rw [abs_of_nonneg hx, abs_of_nonpos (by omega : x.2-y.2 ≤ 0)] at h
    cases b <;> simp [GridCrossing.Adj, normal, orient] <;> omega
  · rw [abs_of_nonpos (by omega : x.1-y.1 ≤ 0), abs_of_nonneg hy] at h
    cases b <;> simp [GridCrossing.Adj, normal, orient] <;> omega
  · rw [abs_of_nonpos (by omega : x.1-y.1 ≤ 0), abs_of_nonpos (by omega : x.2-y.2 ≤ 0)] at h
    cases b <;> simp [GridCrossing.Adj, normal, orient] <;> omega

private theorem conn_normal (s : Finset Cell) (hs : SideConnected s) (b : Bool) (m : Int) :
    WidthLinear.Connected (s.toList.map (normal b m)) := by
  have liftMem (z : Cell) (hz : z ∈ s) : normal b m z ∈ s.toList.map (normal b m) :=
    List.mem_map.mpr ⟨z, by simpa using hz,rfl⟩
  have transport {x y : Cell} (hx : x ∈ s) (r : Relation.ReflTransGen
      (fun a b : Cell => a ∈ s ∧ b ∈ s ∧ |a.1-b.1| + |a.2-b.2| = 1) x y) :
      ∃ l, GridCrossing.Walk (normal b m x) l (normal b m y) ∧
        ∀ z∈normal b m x::l, z∈s.toList.map (normal b m) := by
    induction r with
    | refl => exact ⟨[],GridCrossing.Walk.nil _,by simpa using liftMem _ hx⟩
    | @tail z w _ e ih =>
      obtain ⟨l,wl,hm⟩ := ih
      have hstep : GridCrossing.Walk (normal b m z) [normal b m w] (normal b m w) :=
        GridCrossing.Walk.cons (normal_adj b m z w e.2.2) (GridCrossing.Walk.nil _)
      refine ⟨l++[normal b m w],GridCrossing.walk_append wl hstep,?_⟩
      intro c hc
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hc
      rcases hc with h|h|h
      · exact hm c (List.mem_cons.mpr (Or.inl h))
      · exact hm c (List.mem_cons_of_mem _ h)
      · rw [h]
        exact liftMem w e.2.1
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact transport (by simpa using hu) (hs.2 u (by simpa using hu) v (by simpa using hv))

private def placement (width : Int) (vert swap : Bool) (m : Int) (a : Cell) (sx sy : Int) : WidthLinear.Place :=
  let s := if vert then sy else sx
  let t := if vert then sx else sy
  let q := orient vert a
  let longSign := if swap then t else s
  let transSign := if swap then s else t
  let baseLong := if swap then q.2 else q.1
  let baseTrans := if swap then q.1 else q.2
  ⟨!swap,decide (longSign = -1),decide (transSign = -1),
    baseLong + longSign*m - (if longSign = -1 then width-1 else 0), baseTrans⟩

private theorem placement_eval (width : Int) (vert swap : Bool) (m : Int) (a : Cell) (sx sy : Int)
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) (c : Cell) :
    (placement width vert swap m a sx sy).act width (normal vert m c) =
      orient vert (a.1 + sx*(orient swap c).1, a.2 + sy*(orient swap c).2) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases vert <;> cases swap <;>
    simp [placement, normal, orient, WidthLinear.Place.act, WidthLinear.Place.lon,
      WidthLinear.Place.trans, Prod.ext_iff] <;> omega

private theorem nodupFlat {α β : Type} (f : α → List β) (s : List α)
    (nd : s.Nodup) (hs : ∀ i ∈ s, (f i).Nodup)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ f i, x ∉ f j) : (s.flatMap f).Nodup := by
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

private theorem flatMap_perm {α β : Type} (ids : List α) (f g : α→List β)
    (h : ∀ i∈ids, (f i).Perm (g i)) : (ids.flatMap f).Perm (ids.flatMap g) := by
  induction ids with
  | nil => exact List.Perm.refl _
  | cons i ids ih =>
    simp only [List.flatMap_cons]
    exact (h i (by simp)).append (ih (fun j hj=>h j (by simp [hj])))

theorem exact_linear_width
    (p : Nat) (tiles : Fin p → Finset Cell) (hp : Odd p)
    (hshape : ∀ i, (tiles i).card = p ∧ SideConnected (tiles i))
    (hcong : ∀ i j, Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hboard : ∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : Int) ∧ 0 ≤ z.2 ∧ z.2 < (p : Int))
    (hw : ∃ (i : Fin p) (vertical : Bool) (d : Nat), 0 < d ∧ 10*d + 2 < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → Int := fun z => if vertical then z.2 else z.1
        q b - q a = (p : Int) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) : False := by
  classical
  obtain ⟨root,vert,d,dp,dl,a,ha,b,hb,width,within⟩ := hw
  let m := (orient vert a).1
  let proto := (tiles root).toList.map (normal vert m)
  let ids := (Finset.univ : Finset (Fin p)).toList
  let cells : Fin p → List Cell := fun i => (tiles i).toList.map (orient vert)
  let w : Int := (p:Int)-d
  have inCells (i : Fin p) (z : Cell) (hz : z∈tiles i) : orient vert z∈cells i :=
    List.mem_map.mpr ⟨z,by simpa using hz,rfl⟩
  have inCellsBack (i : Fin p) (z : Cell) (hz : z∈cells i) : orient vert z∈tiles i := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    simpa only [orient_involution] using (show c∈tiles i by simpa using hc)
  have cellND (i : Fin p) : (cells i).Nodup := by
    exact WidthLinear.map_nodup_inj _ _ (Finset.nodup_toList _) (fun _ _ _ _ h=>orient_inj vert h)
  have part : (ids.flatMap cells).Perm (WidthLinear.square p) := by
    refine WidthLinear.nodup_mem_perm _ _ ?_ (WidthLinear.square_nd p) ?_
    · apply nodupFlat _ _ (Finset.nodup_toList _)
      · intro i _; exact cellND i
      · intro i hi j hj hne z hz hz'
        exact (Finset.disjoint_left.mp (hdisj i j hne)) (inCellsBack i z hz) (inCellsBack j z hz')
    · intro z
      rw [WidthLinear.square_mem]
      constructor
      · intro hz
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
        have h := (hboard (orient vert z)).mp ⟨i,inCellsBack i z hi⟩
        have hh := (orient_box vert (orient vert z) p).mpr h
        simpa only [orient_involution] using hh
      · intro hz
        have h := (orient_box vert z p).mpr hz
        obtain ⟨i,hi⟩ := (hboard _).mpr (by simpa [WidthLinear.inBoard] using h)
        exact List.mem_flatMap.mpr ⟨i,by simp [ids],by simpa only [orient_involution] using inCells i _ hi⟩
  have chooseCopies (j : Fin p) : ∃ f : WidthLinear.Place,
      (cells j).Perm (proto.map (f.act w)) := by
    obtain ⟨t,sx,sy,sw,hx,hy,he⟩ := hcong root j
    let f := placement w vert sw m t sx sy
    have fe (z : Cell) : f.act w (normal vert m z) =
        orient vert (t.1 + sx*(orient sw z).1, t.2 + sy*(orient sw z).2) :=
      placement_eval w vert sw m t sx sy hx hy z
    refine ⟨f,WidthLinear.nodup_mem_perm _ _ (cellND j) ?_ ?_⟩
    · change (((tiles root).toList.map (normal vert m)).map (f.act w)).Nodup
      apply WidthLinear.map_nodup_inj
      · exact WidthLinear.map_nodup_inj _ _ (Finset.nodup_toList _) (fun _ _ _ _ h=>normal_inj vert m h)
      · intro x _ y _ h; exact WidthLinear.Place.act_inj w f x y h
    · intro z
      rw [List.map_map]
      constructor
      · intro hz
        obtain ⟨v,hv,hvz⟩ := List.mem_map.mp hz
        obtain ⟨u,hu,huEq⟩ := (he v).mp (by simpa using hv)
        exact List.mem_map.mpr ⟨u,by simpa using hu,(fe u).trans ((congrArg (orient vert) huEq).symm.trans hvz)⟩
      · intro hz
        obtain ⟨u,hu,hez⟩ := List.mem_map.mp hz
        let y := (t.1+sx*(orient sw u).1,t.2+sy*(orient sw u).2)
        have hym : y∈tiles j := (he y).mpr ⟨u, by simpa using hu,rfl⟩
        exact List.mem_map.mpr ⟨y,by simpa using hym,(fe u).symm.trans hez⟩
  choose place ok using chooseCopies
  have mappedPart : ((ids.map place).flatMap fun t=>proto.map (t.act w)).Perm (WidthLinear.square p) := by
    have h := (flatMap_perm ids cells (fun i=>proto.map ((place i).act w)) (fun i _=>ok i)).symm.trans part
    simpa [List.flatMap_map,Function.comp_def] using h
  have odd : p%2=1 := Nat.odd_iff.mp hp
  have widthExact : (orient vert b).1 - (orient vert a).1 = (p:Int)-d-1 := by
    cases vert <;> simpa [orient] using width
  have right : (normal vert m b).1=(p:Int)-d-1 := widthExact
  have bound : ∀ z∈proto, 0 ≤ z.1 ∧ z.1 < (p:Int)-d := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    have h := within c (by simpa using hc)
    have hcBounds : (orient vert a).1 ≤ (orient vert c).1 ∧ (orient vert c).1 ≤ (orient vert b).1 := by
      cases vert <;> simpa [orient] using h
    change 0 ≤ (orient vert c).1-(orient vert a).1 ∧ (orient vert c).1-(orient vert a).1 < (p:Int)-d
    omega
  exact WidthLinear.no_width_partition p d dp dl odd proto
    (by simpa [proto] using (hshape root).1)
    (WidthLinear.map_nodup_inj _ _ (Finset.nodup_toList _) (fun _ _ _ _ h => normal_inj vert m h))
    (conn_normal _ (hshape root).2 vert m)
    (normal vert m a) (normal vert m b)
    (List.mem_map.mpr ⟨a,by simpa using ha,rfl⟩)
    (List.mem_map.mpr ⟨b,by simpa using hb,rfl⟩)
    (by simp [normal,m]) right bound (ids.map place) mappedPart

end WidthLinearLTS

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1.H1 := by
  exact WidthLinearLTS.exact_linear_width
