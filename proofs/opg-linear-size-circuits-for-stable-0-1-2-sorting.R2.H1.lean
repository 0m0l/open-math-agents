import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2

/-
Pairwise compression for thermometer codes. A right-to-left scan
emits a carry per pair and propagates the parity. Sort the carries,
duplicate each entry, insert parity and trim one leading zero if needed.
The size argument counts each emitted AND, OR and NOT individually.
-/

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting

namespace UnarySort

abbrev Input := List (Fin 3)
abbrev Bit := Input → Bool
abbrev Net := List (Op × ℕ × ℕ)

def vals (P : Net) (x : Input) := P.foldl step (enc x)

lemma enc_len (x : Input) : (enc x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change (encSym a ++ enc x).length = 2*(x.length+1)
    rw [List.length_append, ih]
    simp [encSym]; omega

lemma vals_len (P : Net) (x : Input) : (vals P x).length = 2*x.length + P.length := by
  induction P using List.reverseRecOn with
  | nil => exact enc_len x
  | append_singleton P g ih =>
    simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil, step,
      List.length_append, List.length_cons, List.length_nil] at *
    omega

lemma vals_ext {P Q : Net} (h : P <+: Q) (x : Input) (i : ℕ)
    (hi : i < 2*x.length + P.length) :
    (vals Q x).getD i false = (vals P x).getD i false := by
  obtain ⟨T,rfl⟩ := h
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton T g ih =>
      rw [← List.append_assoc]
      have b : i < (vals (P ++ T) x).length := by rw [vals_len,List.length_append]; omega
      unfold vals at *
      rw [List.foldl_append (l' := [g]), List.foldl_cons, List.foldl_nil]
      rw [step]
      rw [List.getD_append _ _ _ _ b, ih]

/-- The wire index is independent of the input, and within the current net. -/
def Wire (n : ℕ) (P : Net) (a : Bit) : Prop :=
  ∃ i < 2*n + P.length, ∀ x : Input, x.length = n → (vals P x).getD i false = a x

def Ready (n : ℕ) (P : Net) (L : List Bit) : Prop :=
  ∀ a ∈ L, Wire n P a

variable {n : ℕ} {P Q : Net} {a b d : Bit} {L : List Bit}

lemma keep (h : Wire n P a) (e : P <+: Q) : Wire n Q a := by
  obtain ⟨i,hi,h⟩ := h
  have := e.length_le
  refine ⟨i, by omega, fun x hx => ?_⟩
  rw [vals_ext e x i (by omega), h x hx]

lemma retain (h : Ready n P L) (e : P <+: Q) : Ready n Q L :=
  fun f hf => keep (h f hf) e

lemma gate (op : Op) (ha : Wire n P a) (hb : Wire n P b) :
    ∃ Q : Net, P <+: Q ∧ Q.length = P.length + 1 ∧
    Wire n Q (fun x => match op with
      | .and => a x && b x
      | .or => a x || b x
      | .not => !a x) := by
  obtain ⟨i,hi,ei⟩ := ha
  obtain ⟨j,hj,ej⟩ := hb
  let g := (op,i,j)
  refine ⟨P ++ [g],List.prefix_append _ _,by simp,2*n + P.length,by simp,?_⟩
  intro x hx
  have le : (vals P x).length = 2*n + P.length := by rw [vals_len,hx]
  have eq : vals (P ++ [g]) x = step (vals P x) g := by simp [vals]
  rw [eq]
  unfold step
  simp only [g,ei x hx,ej x hx]
  rw [List.getD_append_right _ _ _ _ le.le, le, Nat.sub_self]
  rfl

def low (a b : Bit) : Bit := fun x => a x && b x
def high (a b : Bit) : Bit := fun x => a x || b x

lemma cmp (ha : Wire n P a) (hb : Wire n P b) :
    ∃ Q : Net, P <+: Q ∧ Q.length = P.length + 2 ∧
      Wire n Q (low a b) ∧ Wire n Q (high a b) := by
  obtain ⟨R,e,h,w⟩ := gate .and ha hb
  obtain ⟨S,e',h',w'⟩ := gate .or (keep ha e) (keep hb e)
  exact ⟨S,e.trans e',by omega,keep w e',w'⟩

def diff (a b : Bit) : Bit := fun x => high a b x && !low a b x

lemma half (ha : Wire n P a) (hb : Wire n P b) :
    ∃ Q : Net, P <+: Q ∧ Q.length = P.length + 4 ∧
      Wire n Q (low a b) ∧ Wire n Q (diff a b) := by
  obtain ⟨R,e,h,u,v⟩ := cmp ha hb
  obtain ⟨S,f,k,w⟩ := gate .not u u
  obtain ⟨T,g,l,y⟩ := gate .and (keep v f) w
  exact ⟨T,e.trans (f.trans g),by omega,keep u (f.trans g),y⟩

lemma full (ha : Wire n P a) (hb : Wire n P b) (hd : Wire n P d) :
    ∃ (Q : Net) (r s : Bit), P <+: Q ∧ Q.length = P.length + 9 ∧
      Wire n Q r ∧ Wire n Q s ∧ ∀ x,
      2*(r x).toNat + (s x).toNat = (a x).toNat + (b x).toNat + (d x).toNat := by
  obtain ⟨R,e,h,u,v⟩ := half ha hb
  obtain ⟨S,f,k,w,y⟩ := half v (keep hd e)
  obtain ⟨T,g,l,z⟩ := gate .or (keep u f) w
  refine ⟨T,high (low a b) (low (diff a b) d),diff (diff a b) d,
    e.trans (f.trans g),by omega,z,keep y g,?_⟩
  intro x
  dsimp only [diff,high,low]
  cases a x <;> cases b x <;> cases d x <;> rfl

def readBits (L : List Bit) (x : Input) := L.map fun f => f x
def wt (L : List Bit) (x : Input) := (readBits L x).countP id

lemma wt_cons (a : Bit) (L : List Bit) (x : Input) :
    wt (a::L) x = wt L x + (a x).toNat := by
  simp only [wt,readBits,List.map_cons,List.countP_cons,id_eq]
  cases a x <;> rfl

lemma ready_cons : Ready n P (a::L) ↔ Wire n P a ∧ Ready n P L := by
  simp [Ready]

lemma ready_nil (P : Net) (n : ℕ) : Ready n P [] := by simp [Ready]

lemma same (P : Net) : P <+: P := ⟨[], by simp⟩

/-- Process a pair with the parity returned by the tail. -/
lemma pack (hz : Wire n P (fun _ => false)) (h : Ready n P L) :
    ∃ (Q : Net) (C : List Bit) (b : Bit), P <+: Q ∧
      Q.length = P.length + 9 * (L.length / 2) ∧ C.length = L.length / 2 ∧
      Ready n Q C ∧ Wire n Q b ∧ ∀ x, wt L x = 2 * wt C x + (b x).toNat := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨P,[],fun _ => false,same P,rfl,rfl,ready_nil P n,hz,fun _ => rfl⟩
  | singleton a =>
    refine ⟨P,[],a,same P,by simp,by simp,ready_nil P n,(ready_cons.mp h).1,?_⟩
    intro x
    rw [wt_cons]
    simp [wt,readBits]
  | cons_cons a b L ih _ =>
    obtain ⟨ha,ht⟩ := ready_cons.mp h
    obtain ⟨hb,hL⟩ := ready_cons.mp ht
    obtain ⟨R,C,d,e,hR,hC,wC,wd,hw⟩ := ih hL
    obtain ⟨Q,r,s,f,hQ,wr,ws,eq⟩ := full (keep ha e) (keep hb e) wd
    refine ⟨Q,r::C,s,e.trans f,?_,?_,ready_cons.mpr ⟨wr,retain wC f⟩,ws,?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro x
      rw [wt_cons,wt_cons,wt_cons,hw]
      have := eq x
      omega

def pushBit (d : Bool) : List Bool → List Bool
  | [] => [d]
  | a::L => (d && a) :: a :: pushBit (d || a) L

lemma insert_bit (hd : Wire n P d) (h : Ready n P L) :
    ∃ (Q : Net) (R : List Bit), P <+: Q ∧ Q.length = P.length + 2 * L.length ∧
      R.length = 2 * L.length + 1 ∧ Ready n Q R ∧
      ∀ x, readBits R x = pushBit (d x) (readBits L x) := by
  induction L generalizing P d with
  | nil =>
    exact ⟨P,[d],same P,rfl,rfl,ready_cons.mpr ⟨hd,ready_nil P n⟩,fun _ => rfl⟩
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := ready_cons.mp h
    obtain ⟨T,e,k,w,v⟩ := cmp hd ha
    obtain ⟨Q,R,e',k',l,hr,eq⟩ := ih v (retain hL e)
    refine ⟨Q,low d a :: a :: R,e.trans e',?_,?_,ready_cons.mpr
      ⟨keep w e',ready_cons.mpr ⟨keep ha (e.trans e'),hr⟩⟩,?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro x
      change low d a x :: a x :: readBits R x = pushBit (d x) (a x :: readBits L x)
      rw [eq, pushBit]
      rfl

/-- Inserting parity into duplicated unary digits uses only one comparison
per pair. Its second output can be wired straight from the original digit. -/
lemma expand (d : Bool) (z t : ℕ) :
    pushBit d (List.replicate z false ++ List.replicate t true) =
      List.replicate (2*z + (!d).toNat) false ++
        List.replicate (2*t + d.toNat) true := by
  have tail (b : Bool) (m : ℕ) : pushBit b (List.replicate m true) =
      List.replicate (!b).toNat false ++ List.replicate (2*m + b.toNat) true := by
    induction m generalizing b with
    | zero => cases b <;> rfl
    | succ m ih =>
      rw [List.replicate_succ,pushBit,Bool.or_true,ih]
      cases b <;> simp [Bool.toNat, Nat.mul_succ, List.replicate_succ, Nat.add_assoc]
  induction z with
  | zero => simpa using tail d t
  | succ z ih =>
    rw [List.replicate_succ,List.cons_append,pushBit,Bool.and_false,Bool.or_false,ih]
    rw [show 2*(z+1) + (!d).toNat = (2*z + (!d).toNat)+1+1 by omega]
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]

lemma trim {m r w : ℕ} {d : Bool} (hm : r = m / 2) (hw : w ≤ r)
    (h : 2*w + d.toNat ≤ m) :
    (pushBit d (List.replicate (r-w) false ++ List.replicate w true)).drop (2*r+1-m) =
      List.replicate (m-(2*w+d.toNat)) false ++ List.replicate (2*w+d.toNat) true := by
  rw [expand, List.drop_append_of_le_length, List.drop_replicate]
  · congr 2
    cases d <;> simp [Bool.toNat] at * <;> omega
  · rw [List.length_replicate]
    cases d <;> simp [Bool.toNat] at * <;> omega

lemma wt_le (L : List Bit) (x : Input) : wt L x ≤ L.length := by
  unfold wt readBits
  exact List.countP_le_length.trans (List.length_map _).le

def spec (L : List Bit) (x : Input) :=
  List.replicate (L.length - wt L x) false ++ List.replicate (wt L x) true

/-- The recursion shrinks to floor(m/2) wires. Each pair uses nine
gates in the forward scan and two during reconstruction. -/
theorem sort_net (hz : Wire n P (fun _ => false)) (h : Ready n P L) :
    ∃ (Q : Net) (R : List Bit), P <+: Q ∧ Q.length ≤ P.length + 11*(L.length-1) ∧
      R.length = L.length ∧ Ready n Q R ∧ ∀ x, readBits R x = spec L x := by
  generalize ht : L.length = m
  induction m using Nat.strong_induction_on generalizing P L with
  | h m ih =>
    by_cases hm : m ≤ 1
    · refine ⟨P,L,same P,by omega,ht,h,?_⟩
      intro x
      cases L with
      | nil => rfl
      | cons a L =>
        cases L with
        | nil =>
          simp only [spec,wt_cons,readBits,List.map_cons,List.map_nil]
          cases a x <;> rfl
        | cons b L => simp at ht; omega
    obtain ⟨T,C,b,e,hT,hC,wC,wb,eq⟩ := pack hz h
    obtain ⟨U,Y,f,hU,hY,wY,ey⟩ := ih C.length (by omega) (keep hz e) wC rfl
    obtain ⟨Q,Z,g,hQ,hZ,wZ,ez⟩ := insert_bit (keep wb f) wY
    refine ⟨Q, Z.drop (2*C.length+1-m),e.trans (f.trans g),by omega,?_,?_,?_⟩
    · rw [List.length_drop]; omega
    · exact fun a ha => wZ a (List.mem_of_mem_drop ha)
    · intro x
      rw [show readBits (Z.drop (2*C.length+1-m)) x =
          (readBits Z x).drop (2*C.length+1-m) from List.map_drop, ez, ey]
      unfold spec
      rw [eq, ht]
      apply trim (hC.trans (by rw [ht])) (wt_le C x)
      rw [← eq, ← ht]
      exact wt_le L x

def tag (i : ℕ) : Bit := fun x => (enc x).getD (2*i) false
def tags (n : ℕ) : List Bit := (List.range n).map tag

lemma tags_length (n : ℕ) : (tags n).length = n := by simp [tags]

lemma input_ready (n : ℕ) : Ready n [] (tags n) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have := List.mem_range.mp hi
  exact ⟨2*i,by simp; omega,fun _ _ => rfl⟩

lemma expose (x : Input) :
    readBits (tags x.length) x = x.map (fun a => decide (a = 2)) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have shift (i : ℕ) : tag i.succ (a::x) = tag i x := by
      change (encSym a ++ enc x).getD (2 * (i+1)) false = _
      rw [show 2*(i+1) = 2*i+2 by omega]
      rfl
    simp only [readBits,tags,List.length_cons,List.range_succ_eq_map,List.map_cons,
      List.map_map,Function.comp_def,shift] at ih ⊢
    rw [ih]
    rfl

lemma symbols (x : Input) :
    x.countP (fun a => decide (a ≠ 2)) + x.countP (fun a => decide (a = 2)) = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    by_cases e : a = 2 <;> simp only [decide_eq_true_eq] <;> split_ifs <;> omega

lemma tags_spec (x : Input) :
    spec (tags x.length) x =
      List.replicate (x.countP (fun a => decide (a ≠ 2))) false ++
      List.replicate (x.countP (fun a => decide (a = 2))) true := by
  have e : wt (tags x.length) x = x.countP (fun a => decide (a = 2)) := by
    rw [wt, expose, List.countP_map]
    rfl
  unfold spec
  rw [e,tags_length,← symbols x,Nat.add_sub_cancel]

lemma outputs (h : Ready n P L) :
    ∃ outs : List ℕ, ∀ x : Input, x.length = n →
      (Circuit.mk P outs).eval (enc x) = readBits L x := by
  induction L with
  | nil => exact ⟨[],fun _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨⟨i,_,e⟩,t⟩ := ready_cons.mp h
    obtain ⟨os,v⟩ := ih t
    refine ⟨i::os,fun x hx => ?_⟩
    change (vals P x).getD i false :: (Circuit.mk P os).eval (enc x) = a x :: readBits L x
    rw [e x hx,v x hx]

theorem circuit (n : ℕ) :
    ∃ C : Circuit, C.gates.length ≤ 11*n ∧
      ∀ x : Input, x.length = n → C.eval (enc x) =
        List.replicate (x.countP (fun a => decide (a ≠ 2))) false ++
        List.replicate (x.countP (fun a => decide (a = 2))) true := by
  by_cases zero : n = 0
  · refine ⟨⟨[],[]⟩,by simp,fun x hx => ?_⟩
    have : x = [] := List.length_eq_zero_iff.mp (hx.trans zero)
    subst x
    rfl
  have first : Wire n [] (tag 0) := ⟨0,by simp; omega,fun _ _ => rfl⟩
  obtain ⟨T,e,k,w⟩ := gate .not first first
  obtain ⟨P,f,l,z⟩ := gate .and (keep first e) w
  have hz : Wire n P (fun _ => false) := by
    have h : Wire n P (fun x => tag 0 x && !tag 0 x) := z
    simpa using h
  obtain ⟨Q,R,_,b,_,h,eq⟩ := sort_net hz (retain (input_ready n) (e.trans f))
  obtain ⟨os,hout⟩ := outputs h
  refine ⟨⟨Q,os⟩,?_,fun x hx => ?_⟩
  · change Q.length ≤ 11*n
    rw [tags_length] at b
    simp only [List.length_nil] at k
    omega
  · rw [hout x hx,eq, ← hx, tags_spec]

end UnarySort

theorem OMA.solution : OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2.H1 := by
  refine ⟨11,fun n => ?_⟩
  obtain ⟨C,b,h⟩ := UnarySort.circuit n
  exact ⟨C,by omega,h⟩

