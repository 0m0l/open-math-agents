import OMAReductions.R_oeis_a197988_R1_H1_R1
/- Independent direct proof of nonemptiness and finiteness for A197988.
   AI-assisted, OpenAI Codex. This proof establishes the sharper indexed
   count Census.allMarked and the surjection Census.onto. It does not assume
   a bound on the number of darts. It does not establish the unmarked series.
   Apache-2.0. Original statement from Left to Solve. -/
section
open PowerSeries OMA.S_oeis_a197988
namespace Eight
variable {α : Type}
abbrev Fiber (w : α → ℕ) (n : ℕ) := {x : α // w x = n}
noncomputable def gen (w : α → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Nat.card (Fiber w n) : ℚ)
def addW (w : α → ℕ) (k : ℕ) (p : α × ℕ) := w p.1 + k * p.2

def base (w : α → ℕ) (k n : ℕ) (h : n < k) :
    Fiber (addW w k) n ≃ Fiber w n where
  toFun p := ⟨p.val.1,by
    rcases p with ⟨⟨a,j⟩,e⟩
    change w a + k * j = n at e
    change w a = n
    cases j with
    | zero => simpa using e
    | succ j => rw [Nat.mul_succ] at e; omega⟩
  invFun p := ⟨(p.val,0), by simpa [addW] using p.property⟩
  left_inv := by
    rintro ⟨⟨a,j⟩,e⟩
    change w a + k * j = n at e
    cases j with
    | zero => rfl
    | succ j => rw [Nat.mul_succ] at e; omega
  right_inv _ := rfl

def splitW (w : α → ℕ) (k n : ℕ) (h : k ≤ n) :
    Fiber (addW w k) n ≃ Fiber w n ⊕ Fiber (addW w k) (n-k) where
  toFun
    | ⟨(a,0),e⟩ => .inl ⟨a,by simpa [addW] using e⟩
    | ⟨(a,j+1),e⟩ => .inr ⟨(a,j),by simp only [addW,Nat.mul_succ] at *; omega⟩
  invFun
    | .inl p => ⟨(p.val,0), by simpa [addW] using p.property⟩
    | .inr ⟨(a,j),e⟩ => ⟨(a,j+1),by simp only [addW,Nat.mul_succ] at *; omega⟩
  left_inv := by rintro ⟨⟨a,(_|j)⟩,e⟩ <;> rfl
  right_inv := by rintro (⟨a,e⟩|⟨⟨a,j⟩,e⟩) <;> rfl

theorem finiteW (w : α → ℕ) (fw : ∀ n, Finite (Fiber w n)) (k : ℕ) (hk : 0 < k) :
    ∀ n, Finite (Fiber (addW w k) n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have := fw n
    by_cases e : k ≤ n
    · have := ih (n-k) (by omega)
      exact Finite.of_equiv _ (splitW w k n e).symm
    · exact Finite.of_equiv _ (base w k n (by omega)).symm

theorem add_factor (w : α → ℕ) (fw : ∀ n, Finite (Fiber w n)) (k : ℕ) (hk : 0 < k) :
    gen (addW w k) * (1-X^k) = gen w := by
  ext n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
  simp only [gen,coeff_mk]
  by_cases e : k ≤ n
  · have := fw n
    have := finiteW w fw k hk (n-k)
    rw [if_pos e,Nat.card_congr (splitW w k n e),Nat.card_sum,Nat.cast_add,add_sub_cancel_right]
  · rw [if_neg e,sub_zero,Nat.card_congr (base w k n (by omega))]

def charge (i : Fin 8) : ℕ :=
  if i=0 then 1 else if i=1 ∨ i=2 then 2 else if i=3 ∨ i=4 then 4
  else if i=5 then 5 else if i=6 then 6 else 8
abbrev Code := (((Fin 8 × ℕ) × ℕ) × ℕ) × ℕ
def wt : Code → ℕ := addW (addW (addW (addW charge 1) 2) 2) 3

theorem seed : gen charge = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X := by
  have h : gen charge = ∑ i : Fin 8, (X : PowerSeries ℚ) ^ charge i := by
    ext n
    simp only [gen,coeff_mk,map_sum,coeff_X_pow]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp_rw [@eq_comm ℕ n (charge _)]
    rw [Finset.sum_boole]
  rw [h]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change X^1 + (X^2 + (X^2 + (X^4 + (X^4 + (X^5 + (X^6 + (X^8 + 0))))))) = _
  ring

theorem core :
    (∀ n, Finite (Fiber wt n)) ∧
    gen wt * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X := by
  have a : ∀ n, Finite (Fiber charge n) := fun _ => inferInstance
  have b := finiteW _ a 1 (by decide)
  have c := finiteW _ b 2 (by decide)
  have d := finiteW _ c 2 (by decide)
  refine ⟨finiteW _ d 3 (by decide),?_⟩
  rw [show ((1-X)^4 * (1+X)^2 * (1+X+X^2) : PowerSeries ℚ) =
    (1-X^3)*(1-X^2)*(1-X^2)*(1-X^1) by ring]
  unfold wt
  rw [← mul_assoc,← mul_assoc,← mul_assoc,add_factor _ d 3 (by decide),
    add_factor _ c 2 (by decide),add_factor _ b 2 (by decide),add_factor _ a 1 (by decide),seed]

end Eight

open PowerSeries OMA.S_oeis_a197988
namespace Eight
inductive Raw where
  | A (u w z : ℕ)
  | E (w z : ℕ)
  | H (v w : ℕ)
  | B (s u w : ℕ)
  | C (s u v z : ℕ)
  | D (u s r w : ℕ)

def size : Raw → ℕ
  | .A u w z => 1+u+2*w+3*z
  | .E w z => 2+2*w+3*z
  | .H v w => 4+2*v+2*w
  | .B s u w => 2+s+u+2*w
  | .C s u v z => 6+s+u+2*v+3*z
  | .D u s r w => 3+u+s+r+2*w

def box (c : Fin 8) (u v w z : ℕ) : Code := ((((c,u),v),w),z)

def pack : Raw → Code
  | .A u w z => box 0 u 0 w z
  | .E w z => box 2 0 0 w z
  | .H v w => box 2 0 (v+1) w 0
  | .B s u w => if s%2=0 then box 1 u (s/2) w 0 else box 2 (u+1) (s/2) w 0
  | .C s u v z => if s%2=0 then box 2 (u+1) v (s/2) (z+1)
    else if u=0 then box 2 0 (v+1) (s/2) (z+1) else box 7 (u-1) v (s/2) z
  | .D u s r w =>
    if s%2=0 then
      if r%3=0 then box 0 u (s/2+1) w (r/3)
      else if r%3=1 then box 3 u (s/2) w (r/3)
      else box 1 u (s/2) w (r/3+1)
    else if r%3=0 then box 4 u (s/2) w (r/3)
      else if r%3=1 then box 5 u (s/2) w (r/3)
      else box 6 u (s/2) w (r/3)

def unpack (t : Code) : Raw :=
  let ((((c,u),v),w),z) := t
  if c=0 then if v=0 then .A u w z else .D u (2*(v-1)) (3*z) w
  else if c=1 then if z=0 then .B (2*v) u w else .D u (2*v) (3*z-1) w
  else if c=2 then
    if u=0 then
      if v=0 then .E w z
      else if z=0 then .H (v-1) w else .C (2*w+1) 0 (v-1) (z-1)
    else if z=0 then .B (2*v+1) (u-1) w else .C (2*w) (u-1) v (z-1)
  else if c=3 then .D u (2*v) (3*z+1) w
  else if c=4 then .D u (2*v+1) (3*z) w
  else if c=5 then .D u (2*v+1) (3*z+1) w
  else if c=6 then .D u (2*v+1) (3*z+2) w
  else .C (2*w+1) (u+1) v z

set_option maxHeartbeats 1500000 in
theorem left (r : Raw) : unpack (pack r) = r := by
  cases r <;> simp only [pack] <;> (try split_ifs) <;>
    simp +decide [unpack,box] <;> try omega

set_option maxHeartbeats 1500000 in
theorem right (t : Code) : pack (unpack t) = t := by
  rcases t with ⟨⟨⟨⟨c,u⟩,v⟩,w⟩,z⟩
  fin_cases c <;> simp +decide [unpack] <;> (try split_ifs) <;>
    simp +decide [pack,box] <;> (try split_ifs) <;> (try simp_all) <;> omega

set_option maxHeartbeats 1200000 in
theorem preserve (r : Raw) : wt (pack r) = size r := by
  cases r <;> simp only [pack] <;> (try split_ifs) <;>
    simp +decide [box,wt,charge,addW,size] <;> omega

def matchWeight (n : ℕ) : Fiber size n ≃ Fiber wt n where
  toFun r := ⟨pack r.val,(preserve r.val).trans r.property⟩
  invFun t := ⟨unpack t.val,by rw [← preserve,right]; exact t.property⟩
  left_inv r := Subtype.ext (left r.val)
  right_inv t := Subtype.ext (right t.val)

theorem raw_complete :
    (∀ n, Finite (Fiber size n)) ∧
    gen size * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X := by
  have eq : gen size = gen wt := by
    ext n
    simp only [gen,coeff_mk,Nat.card_congr (matchWeight n)]
  rw [eq]
  exact ⟨fun n => by
    have := core.1 n
    exact Finite.of_equiv _ (matchWeight n).symm,core.2⟩

/-- The hypothesis is the unsigned geometric classification, NOT yet formalized. -/
theorem from_geometry
    (geo : ∀ n, 0 < n → Nonempty (Classes (boundary n) ≃ Fiber size n)) :
    (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X := by
  have eq : series = gen size := by
    ext n
    simp only [series,gen,coeff_mk]
    split
    · subst n
      have emp : IsEmpty (Fiber size 0) := by
        constructor
        rintro ⟨r,h⟩
        cases r <;> simp [size] at h
      simp
    · rw [Nat.card_congr (geo n (by omega)).some]
  rw [eq]
  refine ⟨fun n h => ?_,raw_complete.2⟩
  have := raw_complete.1 n
  exact Finite.of_equiv _ (geo n h).some.symm

end Eight

open PowerSeries OMA.S_oeis_a197988
namespace Eight
/-- Unmarked terminal data: triples, oriented neighboring pairs, and sole
hits with h interior moves, t corner moves, final size m, offset m-r and
second parameter y. -/
inductive Record where
 | triple (n y : ℕ)
 | pair (n i j : ℕ)
 | sole (h t m r y : ℕ)

def Good : Record → Prop
 | .triple m y => 0 < m ∧ 2*y ≤ m
 | .pair n i j => i < j ∧ j < n ∧ (if i=0 then 2*j ≤ n else i+j ≤ n)
 | .sole h t m r y =>
   0 < m ∧ 0 < h+t ∧ 2*r ≤ m ∧ (t>0 → r=0) ∧ y < m ∧
   (h+r=0 ∨ 2*(h+r)=m+2*h+3*t → 2*y ≤ m)

def mass : Record → ℕ
 | .triple n _ => n
 | .pair n _ _ => n
 | .sole h t m _ _ => m+2*h+3*t

def ae (m t y : ℕ) : Raw :=
  if 2*y=m then .E (y-1) t else .A (m-1-2*y) y t
def lower : Record → Raw
 | .triple m y => ae m 0 y
 | .pair n i j =>
    if i=0 then .B 0 (n-2*j) (j-1) else .B (j-i) (n-i-j) (i-1)
 | .sole h t m r y =>
    if h=0 then ae m t y
    else if t>0 then .C y (m-1-y) (h-1) (t-1)
    else if 2*r=m ∧ y=r then .H (h-1) (r-1)
    else if y+r < m then .D y r (m-1-(y+r)) (h-1)
    else .D (y+r-m) (m-r) (m-1-y) (h-1)

def upper : Raw → Record
 | .A u w z => if z=0 then .triple (1+u+2*w) w else .sole 0 z (1+u+2*w) 0 w
 | .E w z => if z=0 then .triple (2+2*w) (w+1) else .sole 0 z (2+2*w) 0 (w+1)
 | .B s u w => if s=0 then .pair (2+s+u+2*w) 0 (w+1)
     else .pair (2+s+u+2*w) (w+1) (w+1+s)
 | .C s u v z => .sole (v+1) (z+1) (1+s+u) 0 s
 | .H v w => .sole (v+1) 0 (2+2*w) (w+1) (w+1)
 | .D u s l w => if 2*s≤1+u+s+l then .sole (w+1) 0 (1+u+s+l) s u
     else .sole (w+1) 0 (1+u+s+l) (1+u+s+l-s) (u+s)

theorem valid (q : Raw) : Good (upper q) ∧ mass (upper q) = size q := by
  cases q <;> simp only [upper,size] <;> (try split_ifs) <;>
    simp only [Good,mass] <;> (try split_ifs) <;> (repeat' apply And.intro) <;> intros <;> (try omega)
  all_goals trivial

set_option maxHeartbeats 1800000 in
theorem lift_lower (q : Record) (hq : Good q) : upper (lower q) = q := by
  cases q <;> simp only [Good] at hq <;> (try split_ifs at hq) <;>
    simp only [lower,ae] <;> (try split_ifs) <;>
    simp only [upper] <;> (try split_ifs) <;> (try simp) <;> omega

set_option maxHeartbeats 1800000 in
theorem lower_lift (q : Raw) : lower (upper q) = q := by
  cases q <;> simp only [upper] <;> (try split_ifs) <;>
    simp only [lower,ae] <;> (try split_ifs) <;> (try simp) <;> (try omega)
  all_goals first | contradiction | (simp_all only [and_true] ; omega)

abbrev Terminal (n : ℕ) := {r : Record // Good r ∧ mass r = n}

def terminalEquiv (n : ℕ) : Terminal n ≃ Fiber size n where
  toFun r := ⟨lower r.val, by
    rw [← (valid _).2,lift_lower _ r.property.1,r.property.2]⟩
  invFun q := ⟨upper q.val, (valid _).1, (valid _).2.trans q.property⟩
  left_inv r := Subtype.ext (lift_lower _ r.property.1)
  right_inv q := Subtype.ext (lower_lift _)

def eightClasses (n : ℕ) : Terminal n ≃ Fiber wt n :=
  (terminalEquiv n).trans (matchWeight n)

theorem terminal_complete :
    (∀ n, Finite (Terminal n)) ∧
    (PowerSeries.mk fun n => (Nat.card (Terminal n) : ℚ)) *
      ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X := by
  have h : (PowerSeries.mk fun n => (Nat.card (Terminal n) : ℚ)) = gen size := by
    ext n
    simp only [gen,coeff_mk,Nat.card_congr (terminalEquiv n)]
  rw [h]
  exact ⟨fun n => by
    have := raw_complete.1 n
    exact Finite.of_equiv _ (terminalEquiv n).symm,raw_complete.2⟩

/-- Conditional bridge. The supplied premise is the map classification of
Sections 1-5 of the paper. It is not a theorem of this file. -/
theorem terminal_reduction
    (geometry : ∀ n, 0 < n → Nonempty (Classes (boundary n) ≃ Terminal n)) :
    (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X :=
  from_geometry fun n h => ⟨(geometry n h).some.trans (terminalEquiv n)⟩

end Eight
end

section
/- Local -/
/- Local rim intersection on the exact dart definitions of oeis-a197988.
   The hypotheses in Local are extracted from IsPatch; no disk model is used. -/
open OMA.S_oeis_a197988 Equiv.Perm
namespace Rim
abbrev Dart (M : MapData) := Fin M.size
variable {M : MapData} {w : List ℕ}
structure Local (M : MapData) : Prop where
  inv : ∀ d, M.flip (M.flip d) = d
  loop : ∀ d, ¬ M.turn.SameCycle d (M.flip d)
  simple : ∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e
  faceSimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e
  deg : ∀ d, degree M d = 3 ∨ degree M d = 2

theorem local_of_patch (h : IsPatch w M) : Local M := by
  obtain ⟨hf,hl,hs,_,_,_,_,ha,hd,_⟩ := h
  exact ⟨fun d => (hf d).1, hl, hs, ha, fun d => (hd d).imp_right And.left⟩

variable {x y z : Dart M}
@[simp] theorem orb {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
    b ∈ orbit r a ↔ r.SameCycle a b := by simp [orbit]

theorem sameOrb {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k}
    (h : r.SameCycle a b) : orbit r a = orbit r b := by
  ext c
  simp only [orb]
  exact ⟨h.symm.trans, h.trans⟩

theorem deg_eq (h : M.turn.SameCycle x y) : degree M x = degree M y :=
  congrArg Finset.card (sameOrb h)

theorem step {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : r.SameCycle d (r d) :=
  sameCycle_apply_right.mpr SameCycle.rfl

theorem tailFlip (x : Dart M) : M.turn.SameCycle (M.flip x) (face M x) :=
  step M.turn (M.flip x)

theorem out_step (x : Dart M) : face M x ∈ outside M ↔ x ∈ outside M := by
  simp only [outside, orb, sameCycle_apply_right]

def OnRim (M : MapData) (x : Dart M) := ∃ y ∈ outside M, M.turn.SameCycle x y
def Shared (M : MapData) (x : Dart M) := M.flip x ∈ outside M

theorem Local.move (h : Local M) (x : Dart M) : M.turn x ≠ x := by
  intro e
  have sub : orbit M.turn x ⊆ {x} := by
    intro y hy
    exact Finset.mem_singleton.mpr ((orb.mp hy).eq_of_left e).symm
  have hh := Finset.card_le_card sub
  rw [Finset.card_singleton] at hh
  change degree M x ≤ 1 at hh
  have := h.deg x
  omega

theorem Local.next_ne (h : Local M) (x : Dart M) : face M x ≠ x := by
  intro e
  have t := tailFlip x
  rw [e] at t
  exact h.loop x t.symm

theorem Local.two_ne (h : Local M) (x : Dart M) : face M (face M x) ≠ x := by
  intro e
  have t := tailFlip (face M x)
  rw [e] at t
  have p := h.simple (face M x) (M.flip x) (tailFlip x).symm (by rw [h.inv]; exact t)
  exact h.move (M.flip x) p

theorem Local.pair (h : Local M) (xy : M.turn x = y) (yx : M.turn y = x) :
    degree M x = 2 := by
  have sub : orbit M.turn x ⊆ {x,y} := by
    intro z hz
    obtain ⟨n,rfl⟩ := (orb.mp hz).exists_nat_pow_eq
    clear hz
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton] at *
      rcases ih with a|a
      · exact Or.inr ((congrArg M.turn a).trans xy)
      · exact Or.inl ((congrArg M.turn a).trans yx)
  have hh : degree M x ≤ 2 := (Finset.card_le_card sub).trans Finset.card_le_two
  have := h.deg x
  omega

theorem Local.ofTwo (h : Local M) (d : degree M x = 2)
    (t : M.turn.SameCycle x y) (ne : x ≠ y) : M.turn x = y ∧ M.turn y = x := by
  have sub : ({x,y} : Finset _) ⊆ orbit M.turn x := by
    simp [Finset.insert_subset_iff, SameCycle.rfl,t]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ne]; exact d.le)
  have a : M.turn x ∈ orbit M.turn x := orb.mpr (step _ _)
  have b : M.turn y ∈ orbit M.turn x := orb.mpr (t.trans (step _ _))
  rw [← eq] at a b
  simp only [Finset.mem_insert, Finset.mem_singleton] at a b
  exact ⟨a.resolve_left (h.move x),b.resolve_right (h.move y)⟩

theorem Local.shared_iff (h : Local M) (x : Dart M) :
    Shared M x ↔ M.turn x ∈ outside M := by
  have e := out_step (M.flip x)
  rw [show face M (M.flip x) = M.turn x by change M.turn (M.flip (M.flip x)) = _; rw [h.inv]] at e
  exact e.symm


theorem Local.touch (h : Local M) (u : x ∉ outside M) (t : OnRim M x) :
    Shared M x ∨ Shared M ((face M).symm x) := by
  obtain ⟨y, hy, r⟩ := t
  have ne : x ≠ y := by rintro rfl; exact u hy
  have aux : M.turn x = y ∨ M.turn y = x := by
    by_cases e : M.turn x = y
    · exact Or.inl e
    right
    have s : ({M.turn x,x,y} : Finset _) ⊆ orbit M.turn x := by
      simp [Finset.insert_subset_iff, SameCycle.rfl,r]
    have eq := Finset.eq_of_subset_of_card_le s (by
      rw [Finset.card_insert_of_notMem (by simp [h.move x,e]), Finset.card_pair ne]
      change degree M x ≤ 3
      have := h.deg x
      omega)
    have a : M.turn y ∈ orbit M.turn x := orb.mpr (r.trans (step _ _))
    rw [← eq] at a
    simp only [Finset.mem_insert, Finset.mem_singleton] at a
    exact (a.resolve_left (fun g => ne (M.turn.injective g).symm)).resolve_right (h.move y)
  rcases aux with a|a
  · exact Or.inl ((h.shared_iff x).mpr (a.symm ▸ hy))
  · right
    have b : M.flip ((face M).symm x) = y := M.turn.injective
      (show face M ((face M).symm x) = M.turn y by rw [a,Equiv.apply_symm_apply])
    unfold Shared; rw [b]; exact hy

theorem Local.joint (h : Local M) (a : Shared M x) (b : Shared M (face M x)) :
    degree M (face M x) = 2 := by
  have t : M.turn.SameCycle (M.flip x) (M.turn (face M x)) :=
    (tailFlip x).trans (step _ _)
  have u := h.faceSimple _ _ ((orb.mp a).symm.trans (orb.mp ((h.shared_iff _).mp b))) t
  exact h.pair u.symm rfl

theorem Local.back (h : Local M) (a : Shared M x) (d : degree M x = 2) :
    Shared M ((face M).symm x) := by
  have p := (h.ofTwo d (step M.turn x) (h.move x).symm).2
  have e : M.flip ((face M).symm x) = M.turn x := M.turn.injective
    (show face M ((face M).symm x) = M.turn (M.turn x) by rw [p,Equiv.apply_symm_apply])
  unfold Shared
  rw [e]
  exact (h.shared_iff _).mp a

theorem Local.fwd (h : Local M) (a : Shared M x) (d : degree M (face M x) = 2) :
    Shared M (face M x) := by
  have t := tailFlip x
  have p := h.ofTwo d t.symm (h.move (M.flip x))
  rw [h.shared_iff, p.1]
  exact a

/-- A set of given rim edges in the inner face F. It must be closed
under continuing across bivalent vertices, not necessarily connected. -/
structure Arc (M : MapData) (f : Dart M) (A : Finset (Dart M)) : Prop where
  sub : A ⊆ orbit (face M) f
  shared : ∀ x ∈ A, Shared M x
  left : ∀ x ∈ A, degree M x = 2 → (face M).symm x ∈ A
  right : ∀ x ∈ A, degree M (face M x) = 2 → face M x ∈ A
  stop : ∃ x ∈ A, face M x ∉ A

def vertices (M : MapData) (A : Finset (Dart M)) := A ∪ A.image (face M)
variable {f : Dart M} {A : Finset (Dart M)}

theorem vert (x : Dart M) : x ∈ vertices M A ↔ x ∈ A ∨ (face M).symm x ∈ A := by
  simp only [vertices, Finset.mem_union, Finset.mem_image, ← Equiv.eq_symm_apply]
  simp

theorem Arc.room (a : Arc M f A) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6) :
    (orbit (face M) f \ vertices M A).card ≤ 2 := by
  have sa : A ⊆ vertices M A := Finset.subset_union_left
  have sf : vertices M A ⊆ orbit (face M) f := by
    intro y hy
    rcases Finset.mem_union.mp hy with t|t
    · exact a.sub t
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp t
    exact orb.mpr ((orb.mp (a.sub hz)).trans (step _ _))
  obtain ⟨z,hz,out⟩ := a.stop
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sa).mpr
    ⟨face M z,(vert _).mpr (Or.inr (by simpa using hz)),out⟩)
  rw [Finset.card_sdiff_of_subset sf]
  omega


theorem Arc.free (a : Arc M f A) (h : Local M) (t : Shared M x) (u : x ∉ A) :
    x ∉ vertices M A ∧ face M x ∉ vertices M A := by
  constructor
  · intro hx
    have m := ((vert _).mp hx).resolve_left u
    have b := h.joint (a.shared _ m) (by simpa using t)
    exact u (by simpa using a.right _ m b)
  · intro hx
    have m := ((vert _).mp hx).resolve_right (by simpa using u)
    exact u (by simpa using a.left _ m (h.joint t (a.shared _ m)))

/-- A complete classification of the exceptional case, before a
no-remote-3-3-edge guard is applied. -/
theorem Arc.exceptional (a : Arc M f A) (h : Local M) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6) (hx : x ∈ orbit (face M) f)
    (t : Shared M x) (u : x ∉ A) :
    A.card = 3 ∧ (orbit (face M) f).card = 6 ∧
    orbit (face M) f \ vertices M A = {x,face M x} ∧
    degree M x = 3 ∧ degree M (face M x) = 3 := by
  have fx := orb.mpr ((orb.mp hx).trans (step _ _))
  obtain ⟨l,r⟩ := a.free h t u
  have sub : ({x, face M x} : Finset _) ⊆ orbit (face M) f \ vertices M A := by
    simp [Finset.insert_subset_iff,hx,fx,l,r]
  have eq := (Finset.eq_of_subset_of_card_le sub
    (by rw [Finset.card_pair (h.next_ne x).symm]; exact a.room big lim)).symm
  have pair := congrArg Finset.card eq
  rw [Finset.card_pair (h.next_ne x).symm, Finset.card_sdiff] at pair
  have sa : A ⊆ vertices M A ∩ orbit (face M) f :=
    Finset.subset_inter Finset.subset_union_left a.sub
  obtain ⟨z,hz,out⟩ := a.stop
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sa).mpr
    ⟨face M z,Finset.mem_inter.mpr ⟨(vert _).mpr (Or.inr (by simpa using hz)),
      orb.mpr ((orb.mp (a.sub hz)).trans (step _ _))⟩,out⟩)
  refine ⟨by omega,by omega,eq,?_,?_⟩
  · refine (h.deg x).resolve_right fun d => ?_
    have m := (a.free h (h.back t d) (fun v => l ((vert _).mpr (.inr v)))).1
    have j : (face M).symm x ∈ orbit (face M) f \ vertices M A :=
      Finset.mem_sdiff.mpr ⟨orb.mpr (sameCycle_symm_apply_right.mpr (orb.mp hx)),m⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at j
    rcases j with p|p
    · exact h.next_ne x ((face M).symm_apply_eq.mp p).symm
    · exact h.two_ne x ((face M).symm_apply_eq.mp p).symm
  · refine (h.deg _).resolve_right fun d => ?_
    have m := (a.free h (h.fwd t d) (fun v => r ((vert _).mpr (.inl v)))).2
    have j := Finset.mem_sdiff.mpr ⟨orb.mpr ((orb.mp fx).trans (step _ _)),m⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at j
    exact (j.resolve_left (h.two_ne x)) |> h.next_ne _

/-- Guard only along the exterior face. The protected vertex s is represented
by a dart in the given facial arc (including its last endpoint). -/
def Guard (M : MapData) (s : Dart M) :=
  ∀ y ∈ outside M, degree M y = 3 → degree M (face M y) = 3 →
    M.turn.SameCycle y s ∨ M.turn.SameCycle (face M y) s

theorem Arc.exact_edges (a : Arc M f A) (h : Local M) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6)
    {s : Dart M} (hs : s ∈ vertices M A) (g : Guard M s)
    (hx : x ∈ orbit (face M) f) : Shared M x ↔ x ∈ A := by
  refine ⟨fun t => ?_,a.shared x⟩
  by_contra u
  obtain ⟨_,_,_,dx,dy⟩ := a.exceptional h big lim hx t u
  have p := tailFlip x
  have q := tailFlip (M.flip x)
  rw [h.inv] at q
  have hf : s ∈ orbit (face M) f := by
    rcases Finset.mem_union.mp hs with e|e
    · exact a.sub e
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp e
    exact orb.mpr ((orb.mp (a.sub hz)).trans (step _ _))
  rcases g (M.flip x) t ((deg_eq p).trans dy) ((deg_eq q).symm.trans dx) with j|j
  · have e := h.faceSimple _ _ (((orb.mp hx).trans (step _ _)).symm.trans (orb.mp hf))
      (p.symm.trans j)
    exact (a.free h t u).2 (e.symm ▸ hs)
  · have e := h.faceSimple _ _ ((orb.mp hx).symm.trans (orb.mp hf)) (q.trans j)
    exact (a.free h t u).1 (e.symm ▸ hs)

theorem Arc.exact_vertices (a : Arc M f A) (h : Local M) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6) (inner : f ∉ outside M)
    {s : Dart M} (hs : s ∈ vertices M A) (g : Guard M s)
    (hx : x ∈ orbit (face M) f) : OnRim M x ↔ x ∈ vertices M A := by
  rw [vert]
  have back := a.exact_edges h big lim hs g
    (orb.mpr (sameCycle_symm_apply_right.mpr (orb.mp hx)))
  rw [← a.exact_edges h big lim hs g hx, ← back]
  constructor
  · exact h.touch (fun e => inner (orb.mpr ((orb.mp e).trans (orb.mp hx).symm)))
  · rintro (t|t)
    · exact ⟨_,(h.shared_iff _).mp t,step _ _⟩
    · exact ⟨_,t,by simpa using (tailFlip ((face M).symm x)).symm⟩

theorem patch_intersection (p : IsPatch w M) (a : Arc M f A) (big : 3 ≤ A.card)
    (inner : f ∉ outside M) {s : Dart M} (hs : s ∈ vertices M A) (g : Guard M s)
    (hx : x ∈ orbit (face M) f) :
    (Shared M x ↔ x ∈ A) ∧ (OnRim M x ↔ x ∈ vertices M A) := by
  have hi : orbit (face M) f ∈ inside M := by
    refine Finset.mem_erase.mpr ⟨fun e => inner ?_, Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩⟩
    rw [← e]
    exact orb.mpr SameCycle.rfl
  have ht := p.2.2.2.2.2.2.2.2.2.1 _ hi
  have lim : (orbit (face M) f).card ≤ 6 := by omega
  exact ⟨a.exact_edges (local_of_patch p) big lim hs g hx,
    a.exact_vertices (local_of_patch p) big lim inner hs g hx⟩
end Rim


/- First returns of a rotation permutation. All theorems apply to
   arbitrary finite sets; in particular to a patch after any edge erasures. -/
open Equiv Equiv.Perm
namespace Trace
variable {α β : Type} {p : Perm α} {q : Perm β} {S : α → Prop} {T : β → Prop}
  {x y z : α}

inductive Jump (p : Perm α) (S : α → Prop) : α → α → Prop where
| hit {a} : S (p a) → Jump p S a (p a)
| skip {a b} : ¬ S (p a) → Jump p S (p a) b → Jump p S a b

theorem Jump.terminal (j : Jump p S x y) : S y := by
  induction j with
  | hit h => exact h
  | skip _ _ ih => exact ih

theorem Jump.unique (j : Jump p S x y) (k : Jump p S x z) : y = z := by
  induction j with
  | hit h =>
    cases k with
    | hit => rfl
    | skip e => exact (e h).elim
  | skip h _ ih =>
    cases k with
    | hit e => exact (h e).elim
    | skip _ k => exact ih k

theorem Jump.drop (j : Jump p S x y) (e : ¬ S (p x)) : Jump p S (p x) y := by
  cases j with
  | hit k => exact (e k).elim
  | skip _ k => exact k

theorem Jump.cycle (j : Jump p S x y) : p.SameCycle x y := by
  induction j with
  | hit => exact sameCycle_apply_right.mpr SameCycle.rfl
  | skip _ _ ih => exact sameCycle_apply_left.mp ih

theorem Jump.addLast (j : Jump p S x y) {U : α → Prop}
    (sub : ∀ a, U a → S a) (m : ¬ U y) (k : Jump p U y z) : Jump p U x z := by
  induction j with
  | hit => exact .skip m k
  | skip h _ ih => exact .skip (fun t => h (sub _ t)) (ih m k)

theorem Jump.restrict (j : Jump p S x y) {U : α → Prop}
    (sub : ∀ a, U a → S a) (m : U y) : Jump p U x y := by
  induction j with
  | hit => exact .hit m
  | skip h _ ih => exact .skip (fun t => h (sub _ t)) (ih m)

theorem Jump.reverse (j : Jump p S x y) (h : S x) : Jump p.symm S y x := by
  suffices aux : ∀ a b, Jump p S a b → ∀ c, Jump p.symm S a c → ¬ S a →
      Jump p.symm S b c by
    cases j with
    | hit => simpa using (Jump.hit (p := p.symm) (S := S) (a := p x) (by simpa))
    | skip e r =>
      exact aux _ _ r x (by simpa using (Jump.hit (p := p.symm) (S := S) (a := p x)
        (by simpa using h))) e
  intro a b r
  induction r with
  | hit =>
    intro c u v
    exact .skip (by simpa) (by simpa)
  | skip e _ ih =>
    intro c u v
    exact ih c (.skip (by simpa) (by simpa)) e

theorem Jump.map (j : Jump p S x y) (f : α → β)
    (c : ∀ a, f (p a) = q (f a)) (e : ∀ a, T (f a) ↔ S a) :
    Jump q T (f x) (f y) := by
  induction j with
  | hit h => rw [c]; exact .hit (by rw [← c]; exact (e _).mpr h)
  | skip h _ ih => exact .skip (by rw [← c,e]; exact h) (by rwa [← c])

variable [Finite α]

theorem exists_jump (p : Perm α) (s : S x) : ∃ y, Jump p S x y := by
  suffices aux : ∀ n : ℕ, ∀ a, S ((p ^ (n+1)) a) → ∃ y, Jump p S a y by
    apply aux (orderOf p - 1) x
    rw [Nat.sub_add_cancel (orderOf_pos p),pow_orderOf_eq_one]
    exact s
  intro n
  induction n with
  | zero =>
    intro a t
    rw [pow_one] at t
    exact ⟨_,.hit t⟩
  | succ n ih =>
    intro a t
    by_cases e : S (p a)
    · exact ⟨_,.hit e⟩
    rw [pow_succ,Equiv.Perm.mul_apply] at t
    obtain ⟨y,r⟩ := ih _ t
    exact ⟨_,.skip e r⟩

noncomputable def next (p : Perm α) (S : α → Prop) (u : Subtype S) : Subtype S :=
  ⟨(exists_jump p u.property).choose, (exists_jump p u.property).choose_spec.terminal⟩

theorem spec (p : Perm α) (S : α → Prop) (u : Subtype S) :
    Jump p S u.val (next p S u).val := (exists_jump p u.property).choose_spec

noncomputable def cut (p : Perm α) (S : α → Prop) : Perm (Subtype S) where
  toFun := next p S
  invFun := next p.symm S
  left_inv u := Subtype.ext ((spec p.symm S _).unique ((spec p S u).reverse u.property))
  right_inv u := Subtype.ext ((spec p S _).unique ((spec p.symm S u).reverse u.property))

theorem cut_spec (p : Perm α) (S : α → Prop) (u : Subtype S) :
    Jump p S u.val (cut p S u).val := spec _ _ _

theorem cut_inv (p : Perm α) (S : α → Prop) : cut p.symm S = (cut p S).symm := rfl

theorem nested {U : α → Prop} (sub : ∀ a, U a → S a) {a b : Subtype S}
    (j : Jump (cut p S) (fun v => U v.val) a b) : Jump p U a.val b.val := by
  induction j with
  | hit h => exact (cut_spec _ _ _).restrict sub h
  | skip h _ ih => exact (cut_spec _ _ _).addLast sub h ih

theorem order_independent {U : α → Prop} (sub : ∀ a, U a → S a)
    (p : Perm α) (a : Subtype U) :
    (cut (cut p S) (fun v => U v.val) ⟨⟨a.val,sub a.val a.property⟩,a.property⟩).val.val =
      (cut p U a).val :=
  (nested sub (cut_spec _ _ _)).unique (cut_spec _ _ _)

theorem equivariant [Finite β] (f : α → β)
    (c : ∀ a, f (p a) = q (f a)) (e : ∀ a, T (f a) ↔ S a) (a : Subtype S) :
    f (cut p S a).val = (cut q T ⟨f a.val,(e a.val).mpr a.property⟩).val :=
  ((cut_spec _ _ _).map f c e).unique (cut_spec q T ⟨f a.val,(e a.val).mpr a.property⟩)

theorem mirror [Finite β] (f : α → β)
    (c : ∀ a, f (p a) = q.symm (f a)) (e : ∀ a, T (f a) ↔ S a) (a : Subtype S) :
    f (cut p S a).val = ((cut q T).symm ⟨f a.val,(e a.val).mpr a.property⟩).val :=
  equivariant f c e a


theorem cycles (a b : Subtype S) :
    (cut p S).SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameCycle.rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ih.trans (cut_spec _ _ _).cycle
  · intro h
    have aux : ∀ n : ℕ, ∀ d : α, ∀ u : Subtype S, Jump p S d u.val →
        (p ^ (n+1)) d = b.val → (cut p S).SameCycle u b := by
      intro n
      induction n with
      | zero =>
        intro d u j t
        rw [pow_one] at t
        have e := j.unique (.hit (by rw [t]; exact b.property))
        exact (Subtype.ext (e.trans t)).sameCycle _
      | succ n ih =>
        intro d u j t
        rw [pow_succ,Equiv.Perm.mul_apply] at t
        by_cases e : S (p d)
        · have r := j.unique (.hit e)
          rw [← r] at t
          exact sameCycle_apply_left.mp (ih _ _ (cut_spec p S u) t)
        · exact ih _ _ (j.drop e) t
    obtain ⟨n,eq⟩ := h.exists_nat_pow_eq
    cases n with
    | zero => exact (Subtype.ext (show a.val = b.val from eq)).sameCycle _
    | succ n => exact sameCycle_apply_left.mp (aux n _ _ (cut_spec p S a) eq)

/-- Uniqueness of restoration. Store the edges of the permutation graph
incident to erased darts, and the smaller rotation. -/
theorem restore_unique {r : Perm α}
    (same : cut p S = cut r S)
    (attach : ∀ d, (¬ S d ∨ ¬ S (p d) ∨ ¬ S (r d)) → p d = r d) : p = r := by
  ext d
  by_cases a : S d
  · by_cases b : S (p d)
    · by_cases c : S (r d)
      · have e := (cut_spec p S ⟨d,a⟩).unique (.hit b)
        rw [same] at e
        exact e.symm.trans ((cut_spec r S ⟨d,a⟩).unique (.hit c))
      exact attach d (.inr (.inr c))
    exact attach d (.inr (.inl b))
  exact attach d (.inl a)

end Trace


open Equiv Equiv.Perm
namespace Trace
variable {α : Type} {p r : Perm α} {S : α → Prop} {x y z : α}

/-- Moving the start of a jump leaves its terminal point unchanged
when the first arrow matches and the erased sources agree. -/
theorem Jump.transfer (j : Jump p S x y)
    (off : ∀ d, ¬ S d → p d = r d) (e : p x = r z) : Jump r S z y := by
  induction j generalizing z with
  | hit t =>
    rw [e] at t ⊢
    exact .hit t
  | skip h _ ih =>
    exact .skip (by rwa [← e]) (ih (by rw [← e]; exact off _ h))

variable [Finite α]

/-- Only outgoing arrows of deleted darts need to be prescribed.
No information about arrows starting in the retained set is required. -/
theorem unique_from_erased (same : cut p S = cut r S)
    (off : ∀ d, ¬ S d → p d = r d) : p = r := by
  ext d
  by_cases t : S d
  · obtain ⟨u,e⟩ := r.surjective (p d)
    have b : S u := by
      by_contra h
      exact h ((p.injective ((off _ h).trans e)).symm ▸ t)
    have a := ((cut_spec p S ⟨d,t⟩).transfer off e.symm).unique (cut_spec r S ⟨u,b⟩)
    rw [same] at a
    have k : d = u := congrArg Subtype.val ((cut r S).injective (Subtype.ext a))
    exact e.symm.trans (congrArg r k.symm)
  exact off d t

/-- An arbitrary injection on the erased sources can be combined with any
rotation on the survivors to give exactly one permutation of all darts. -/
theorem restore (S : α → Prop) (g : {d // ¬ S d} ↪ α) (t : Perm (Subtype S)) :
    ∃! p : Perm α, cut p S = t ∧ ∀ d : {d // ¬ S d}, p d.val = g d := by
  classical
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair (fun d : {d // ¬ S d} => d.val)
    g Subtype.val_injective g.injective
  let u : Perm (Subtype S) := t.trans (cut p S).symm
  let r := (u.extendDomain (Equiv.refl (Subtype S))).trans p
  have off : ∀ d, ¬ S d → p d = r d := by
    intro d h
    simp only [r,Equiv.trans_apply, Perm.extendDomain_apply_not_subtype _ _ h]
  have ct : cut r S = t := by
    ext a
    have e : p (u a).val = r a.val := by
      change p (u a).val = p ((u.extendDomain (Equiv.refl (Subtype S))) a.val)
      rw [Perm.extendDomain_apply_subtype _ _ a.property]
      rfl
    have eq := (cut_spec r S a).unique ((cut_spec p S (u a)).transfer off e)
    simpa [u] using eq
  refine ⟨r,⟨ct,fun d => (off _ d.property).symm.trans (hp d)⟩,?_⟩
  intro q hq
  apply unique_from_erased (hq.1.trans ct.symm)
  intro d hd
  exact (hq.2 ⟨d,hd⟩).trans ((hp ⟨d,hd⟩).symm.trans (off d hd))

noncomputable def factor (S : α → Prop) :
    Perm α ≃ Perm (Subtype S) × ({d // ¬ S d} ↪ α) :=
  Equiv.ofBijective
    (fun p : Perm α => (cut p S, (⟨fun d => p d.val,
      p.injective.comp Subtype.val_injective⟩ : {d // ¬ S d} ↪ α))) (by
        constructor
        · intro p r h
          exact unique_from_erased (congrArg Prod.fst h)
            (fun d hd => congrArg (fun k : Perm (Subtype S) × ({d // ¬ S d} ↪ α) =>
              k.2 ⟨d,hd⟩) h)
        · rintro ⟨t,g⟩
          obtain ⟨p,⟨ct,h⟩,_⟩ := restore S g t
          exact ⟨p, Prod.ext ct (Function.Embedding.ext h)⟩)
end Trace

open Equiv Equiv.Perm OMA.S_oeis_a197988 Rim
namespace Surgery
variable {α β : Type} [Finite α]

theorem transport {p : Perm α} {q : Perm β} (e : α → β)
    (h : ∀ x, e (p x) = q (e x)) {x y : α} (c : p.SameCycle x y) :
    q.SameCycle (e x) (e y) := by
  obtain ⟨n,rfl⟩ := c.exists_nat_pow_eq
  clear c
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,h]; exact sameCycle_apply_right.mpr ih

variable {M N : MapData} {w : List ℕ}

/-- A flip-stable surviving set with explicit renumbering and exterior witness. -/
structure Keep (M : MapData) where
  S : Dart M → Prop
  stable : ∀ x, S (M.flip x) ↔ S x
  n : ℕ
  e : Subtype S ≃ Fin n
  root : Subtype S

noncomputable def number (M : MapData) (S : Dart M → Prop)
    (h : ∀ d, S (M.flip d) ↔ S d) (d : Subtype S) : Keep M :=
  by
    letI := Fintype.ofFinite (Subtype S)
    exact ⟨S,h,_,Fintype.equivFin _,d⟩

namespace Keep
variable (K : Keep M)
noncomputable def small : MapData where
  size := K.n
  flip := K.e.permCongr (M.flip.subtypePerm K.stable)
  turn := K.e.permCongr (Trace.cut M.turn K.S)
  root := K.e K.root

def old (x : Dart K.small) : Dart M := (K.e.symm x).val

theorem inj : Function.Injective K.old :=
  fun _ _ h => K.e.symm.injective (Subtype.ext h)

theorem flip (x : Dart K.small) :
    K.old (K.small.flip x) = M.flip (K.old x) := by
  change (K.e.symm (K.e ((M.flip.subtypePerm K.stable) (K.e.symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem turn (x : Dart K.small) :
    K.e.symm (K.small.turn x) = Trace.cut M.turn K.S (K.e.symm x) :=
  K.e.symm_apply_apply _

theorem step_turn (x : Subtype K.S) :
    K.e (Trace.cut M.turn K.S x) = K.small.turn (K.e x) := by
  change _ = K.e (Trace.cut M.turn K.S (K.e.symm (K.e x)))
  rw [Equiv.symm_apply_apply]

theorem vertex (x y : Dart K.small) :
    K.small.turn.SameCycle x y ↔ M.turn.SameCycle (K.old x) (K.old y) := by
  change _ ↔ M.turn.SameCycle (K.e.symm x).val (K.e.symm y).val
  rw [← Trace.cycles]
  refine ⟨transport K.e.symm K.turn,fun h => ?_⟩
  have t := transport K.e K.step_turn h
  have ex : K.e (K.e.symm x) = x := K.e.apply_symm_apply x
  have ey : K.e (K.e.symm y) = y := K.e.apply_symm_apply y
  exact (ex.symm.sameCycle K.small.turn).trans (t.trans (ey.sameCycle _))

theorem follow (x : Dart K.small) (h : K.S (face M (K.old x))) :
    K.old (face K.small x) = face M (K.old x) := by
  change (K.e.symm (K.small.turn (K.small.flip x))).val = _
  rw [K.turn]
  have e : face M (K.old x) = M.turn (K.e.symm (K.small.flip x)).val :=
    congrArg M.turn (K.flip x).symm
  rw [e] at h ⊢
  exact (Trace.cut_spec _ _ _).unique (.hit h)

theorem simple (p : IsPatch w M) :
    (∀ d, K.small.flip (K.small.flip d) = d ∧ K.small.flip d ≠ d) ∧
    (∀ d, ¬ K.small.turn.SameCycle d (K.small.flip d)) ∧
    (∀ d e, K.small.turn.SameCycle d e →
      K.small.turn.SameCycle (K.small.flip d) (K.small.flip e) → d = e) := by
  refine ⟨fun d => ⟨K.inj ?_, fun h => ?_⟩,fun d h => ?_,fun d e a b => K.inj ?_⟩
  · rw [K.flip,K.flip,(p.1 _).1]
  · exact (p.1 (K.old d)).2 ((K.flip d).symm.trans (congrArg _ h))
  · rw [K.vertex,K.flip] at h
    exact p.2.1 _ h
  · rw [K.vertex,K.flip,K.flip] at b
    exact p.2.2.1 _ _ ((K.vertex d e).mp a) b

/-- The face prescribed on erased darts determines their turn, since
the surviving set is closed under flip. -/
theorem restore_map (iv : ∀ x, M.flip (M.flip x) = x)
    (g : {d // ¬ K.S d} ↪ Dart M) (t : Perm (Subtype K.S)) :
    ∃! r : Perm (Dart M), Trace.cut r K.S = t ∧
      ∀ d : {d // ¬ K.S d}, (r * M.flip) d.val = g d := by
  let j : {d // ¬ K.S d} → {d // ¬ K.S d} :=
    fun d => ⟨M.flip d.val,fun h => d.property ((K.stable _).mp h)⟩
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (M.flip.injective (congrArg Subtype.val h))
  let k : {d // ¬ K.S d} ↪ Dart M := ⟨fun d => g (j d),g.injective.comp hj⟩
  obtain ⟨r,⟨cr,hr⟩,u⟩ := Trace.restore K.S k t
  refine ⟨r,⟨cr,fun d => ?_⟩,?_⟩
  · have eq : j (j d) = d := Subtype.ext (iv d.val)
    exact (hr (j d)).trans (congrArg g eq)
  · intro q hq
    apply u
    refine ⟨hq.1,fun d => ?_⟩
    have e : q (M.flip (M.flip d.val)) = g (j d) := hq.2 (j d)
    rw [iv] at e
    exact e
end Keep


namespace Keep
variable (K : Keep M) (L : Keep N) (h : Dart M ≃ Dart N)
    (a : ∀ x, K.S x ↔ L.S (h x))

noncomputable def liftIso (a : ∀ x, K.S x ↔ L.S (h x)) : Dart K.small ≃ Dart L.small :=
  K.e.symm.trans ((h.subtypeEquiv a).trans L.e)

theorem lift_old (x : Dart K.small) : L.old (K.liftIso L h a x) = h (K.old x) := by
  change (L.e.symm (L.e ((h.subtypeEquiv a) (K.e.symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem old_root : K.old K.small.root = K.root.val := congrArg Subtype.val
  (K.e.symm_apply_apply K.root)

theorem inverse_turn (x : Dart K.small) :
    K.e.symm (K.small.turn.symm x) = (Trace.cut M.turn K.S).symm (K.e.symm x) := by
  apply (Trace.cut M.turn K.S).injective
  rw [← K.turn,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- Sufficient compatibility of the selected new outer darts, including the
flip correction in the reflected clause of the official Isomorphic relation. -/
theorem iso (a : ∀ x, K.S x ↔ L.S (h x))
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (tr : ((∀ d, h (M.turn d) = N.turn (h d)) ∧ h K.root.val = L.root.val) ∨
      ((∀ d, h (M.turn d) = N.turn.symm (h d)) ∧ N.flip (h K.root.val) = L.root.val)) :
    Isomorphic K.small L.small := by
  refine ⟨K.liftIso L h a, fun d => L.inj ?_, ?_⟩
  · rw [K.lift_old,L.flip,K.lift_old,K.flip,hf]
  rcases tr with ⟨t,r⟩|⟨t,r⟩
  · left
    constructor
    · intro d
      apply L.inj
      rw [K.lift_old]
      have e : L.e.symm (K.liftIso L h a d) = (h.subtypeEquiv a) (K.e.symm d) :=
        Subtype.ext (K.lift_old L h a d)
      unfold old
      rw [K.turn,L.turn,e]
      exact Trace.equivariant (T := L.S) h t (fun x => (a x).symm) (K.e.symm d)
    · exact (L.inj (by rw [K.lift_old,K.old_root,L.old_root,r])).sameCycle _
  · right
    constructor
    · intro d
      apply L.inj
      rw [K.lift_old]
      have e : L.e.symm (K.liftIso L h a d) = (h.subtypeEquiv a) (K.e.symm d) :=
        Subtype.ext (K.lift_old L h a d)
      unfold old
      rw [K.turn,L.inverse_turn,e]
      exact Trace.mirror (T := L.S) h t (fun x => (a x).symm) (K.e.symm d)
    · exact (L.inj (by rw [L.flip,K.lift_old,K.old_root,L.old_root,r])).sameCycle _
end Keep
end Surgery


open Equiv Equiv.Perm OMA.S_oeis_a197988 Rim
namespace Surgery
variable {α : Type} {p q : Perm α} {xs : List α} {x : α}
def Runs (p : Perm α) (xs : List α) (x : α) :=
  (xs ++ [x]).IsChain (fun a b => p a = b)

theorem runs_iff (h : Runs p xs x) : Runs q xs x ↔ ∀ a ∈ xs, q a = p a := by
  unfold Runs at *
  induction xs with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.isChain_pair] at h ⊢
      simp [h]
    | cons b l =>
      simp only [List.cons_append,List.isChain_cons_cons] at h ⊢
      simp only [List.cons_append] at ih
      rw [ih h.2]
      simp only [List.forall_mem_cons,h.1]

/-- Two ordered strings of deleted darts and two surviving target darts
specify the restored rotation uniquely. There are no conditions on the
rest of the smaller rotation, or on the lengths of the strings. -/
theorem two_chains {M : MapData} (K : Keep M) (iv : ∀ x, M.flip (M.flip x) = x)
    (xs ys : List (Dart M)) (x y : Dart M)
    (cover : ∀ d, ¬ K.S d ↔ d ∈ xs ∨ d ∈ ys)
    (fresh : ((xs ++ [x]) ++ (ys ++ [y])).Nodup)
    (t : Perm (Subtype K.S)) :
    ∃! r : Perm (Dart M), Trace.cut r K.S = t ∧
      Runs (r * M.flip) xs x ∧ Runs (r * M.flip) ys y := by
  let l := (xs ++ [x]) ++ (ys ++ [y])
  let p := l.formPerm
  have h : l.IsChain (fun a b => p a = b) :=
    List.isChain_iff_getElem.mpr (l.formPerm_apply_lt_getElem fresh)
  have hx : Runs p xs x := h.left_of_append
  have hy : Runs p ys y := h.right_of_append
  let g : {d // ¬ K.S d} ↪ Dart M := ⟨fun d => p d.val,p.injective.comp Subtype.val_injective⟩
  obtain ⟨r,⟨ct,k⟩,uniq⟩ := K.restore_map iv g t
  refine ⟨r,⟨ct,(runs_iff hx).mpr ?_,(runs_iff hy).mpr ?_⟩,?_⟩
  · exact fun d hd => k ⟨d,(cover d).mpr (.inl hd)⟩
  · exact fun d hd => k ⟨d,(cover d).mpr (.inr hd)⟩
  · rintro s ⟨e,u,v⟩
    apply uniq
    refine ⟨e,fun d => ?_⟩
    rcases (cover _).mp d.property with a|a
    · exact (runs_iff hx).mp u _ a
    · exact (runs_iff hy).mp v _ a

variable {M : MapData} {f : Dart M} {A : Finset (Dart M)}
def ErasedDart (M : MapData) (A : Finset (Dart M)) (d : Dart M) := d ∈ A ∨ M.flip d ∈ A

theorem flip_closed (h : Local M) (A : Finset (Dart M)) (d : Dart M) :
    ¬ ErasedDart M A (M.flip d) ↔ ¬ ErasedDart M A d := by
  unfold ErasedDart
  rw [h.inv,or_comm]

/-- Two consecutive erased darts at a vertex force the entire vertex
to disappear. Indeed they belong to the same two faces. -/
theorem two_erased (h : Local M) (a : Arc M f A) (d : Dart M)
    (u : ErasedDart M A d) (v : ErasedDart M A (M.turn d)) :
    M.turn (M.turn d) = d := by
  have of1 : ∀ z ∈ A, z ∈ orbit (face M) f := fun _ m => a.sub m
  have of2 : ∀ z, M.flip z ∈ A → z ∈ outside M := by
    intro z hz
    have t := a.shared _ hz
    unfold Shared at t
    rwa [h.inv] at t
  rcases u with l|l <;> rcases v with r|r
  · exact (h.move d (h.faceSimple _ _
      ((orb.mp (of1 _ r)).symm.trans (orb.mp (of1 _ l))) (step _ _).symm)).elim
  · have j := orb.mp (of1 _ r)
    have b := j.trans (step _ _)
    rw [show face M (M.flip (M.turn d)) = M.turn (M.turn d) by
      change M.turn (M.flip (M.flip _)) = _; rw [h.inv]] at b
    exact h.faceSimple _ _ (b.symm.trans (orb.mp (of1 _ l)))
      ((step _ _).trans (step _ _)).symm
  · have b := (h.shared_iff _).mp (a.shared _ r)
    exact h.faceSimple _ _ ((orb.mp b).symm.trans (orb.mp (of2 _ l)))
      ((step _ _).trans (step _ _)).symm
  · exact (h.move d (h.faceSimple _ _
      ((orb.mp (of2 _ r)).symm.trans (orb.mp (of2 _ l))) (step _ _).symm)).elim

/-- Exact splice rule at every retained face dart. If the next dart is
deleted, jump to the other face once. No longer search is necessary. -/
theorem splice (h : Local M) (a : Arc M f A) (K : Keep M)
    (kept : ∀ d, K.S d ↔ ¬ ErasedDart M A d) (x : Dart K.small)
    (hit : ErasedDart M A (face M (K.old x))) :
    K.old (face K.small x) = face M (M.flip (face M (K.old x))) := by
  let z := K.e.symm (K.small.flip x)
  have e : face M (K.old x) = M.turn z.val := congrArg M.turn (K.flip x).symm
  rw [e] at hit ⊢
  have ok : K.S (M.turn (M.turn z.val)) := by
    apply (kept _).mpr
    intro bad
    have c := M.turn.injective (two_erased h a (M.turn z.val) hit bad)
    exact (kept _).mp z.property (c ▸ bad)
  have eq : face M (M.flip (M.turn z.val)) = M.turn (M.turn z.val) := by
    change M.turn (M.flip (M.flip _)) = _
    rw [h.inv]
  rw [eq]
  change (K.e.symm (K.small.turn (K.small.flip x))).val = _
  rw [K.turn]
  exact (Trace.cut_spec _ _ z).unique
    (.skip (fun m => (kept _).mp m hit) (.hit ok))

end Surgery

open Equiv Equiv.Perm OMA.S_oeis_a197988 Rim
namespace Surgery
variable {α : Type} {p : Perm α} {a b x z : α} {l : List α}

theorem Runs.last (h : Runs p (l ++ [b]) x) : p b = x := by
  unfold Runs at h
  rw [List.append_assoc] at h
  exact (List.isChain_pair (R := fun a b => p a = b) (x := b) (y := x)).mp h.right_of_append

theorem Runs.pre (h : Runs p (a :: l) x) (u : z ∈ l) :
    ∃ d ∈ a :: l, p d = z := by
  induction l generalizing a with
  | nil => simp at u
  | cons d l ih =>
    unfold Runs at h
    simp only [List.cons_append,List.isChain_cons_cons] at h
    rcases List.mem_cons.mp u with rfl|v
    · exact ⟨a,List.mem_cons_self,h.1⟩
    obtain ⟨j,k,w⟩ := ih (a := d) h.2 v
    exact ⟨j,List.mem_cons_of_mem _ k,w⟩

/-- The incoming face transition at a surviving dart cannot enter the
interior of one of the two prescribed strings. -/
theorem first_only {M : MapData} (K : Keep M) {r : Perm (Dart M)}
    {a x : Dart M} {l : List (Dart M)} (h : Runs (r * M.flip) (a :: l) x)
    (er : ∀ d ∈ a :: l, ¬ K.S d) (u : Subtype K.S)
    (t : r u.val ∈ a :: l) : r u.val = a := by
  rcases List.mem_cons.mp t with e|m
  · exact e
  obtain ⟨d,hd,g⟩ := h.pre m
  have eq : M.flip d = u.val := r.injective g
  exact (er d hd ((K.stable _).mp (eq.symm ▸ u.property))).elim

/-- At a surviving source with the old (small) next dart v, the enlarged
rotation goes to b when v=x, to a when v=y, and otherwise still to v.
This is a formula at *all* surviving sources, including the predecessors
of the two attachment sites. -/
theorem exchange {M : MapData} (K : Keep M)
    (iv : ∀ d, M.flip (M.flip d) = d)
    (r : Perm (Dart M)) (a b x y : Dart M) (l m : List (Dart M))
    (hx : K.S x) (hy : K.S y) (ne : x ≠ y)
    (cover : ∀ d, ¬ K.S d ↔ d ∈ a :: (l ++ [M.flip b]) ∨ d ∈ b :: (m ++ [M.flip a]))
    (X : Runs (r * M.flip) (a :: (l ++ [M.flip b])) x)
    (Y : Runs (r * M.flip) (b :: (m ++ [M.flip a])) y)
    (u : Subtype K.S) :
    let v := (Trace.cut r K.S u).val
    r u.val = if v = x then b else if v = y then a else v := by
  have ra : r a = y := by
    have g : Runs (r * M.flip) ((b::m) ++ [M.flip a]) y := Y
    simpa only [Perm.mul_apply,iv] using g.last
  have rb : r b = x := by
    have g : Runs (r * M.flip) ((a::l) ++ [M.flip b]) x := X
    simpa only [Perm.mul_apply,iv] using g.last
  have ea : ¬ K.S a := (cover a).mpr (.inl List.mem_cons_self)
  have eb : ¬ K.S b := (cover b).mpr (.inr List.mem_cons_self)
  have j := Trace.cut_spec r K.S u
  dsimp only
  by_cases ok : K.S (r u.val)
  · have nx : r u.val ≠ x := fun e => eb ((r.injective (e.trans rb.symm)) ▸ u.property)
    have ny : r u.val ≠ y := fun e => ea ((r.injective (e.trans ra.symm)) ▸ u.property)
    rw [j.unique (.hit ok),if_neg nx,if_neg ny]
  rcases (cover _).mp ok with left|right
  · have e := first_only K X (fun d t => (cover d).mpr (.inl t)) u left
    have v : r (r u.val) = y := by rw [e,ra]
    have endpt := (j.unique (.skip ok (.hit (v.symm ▸ hy)))).trans v
    rw [endpt,if_neg ne.symm,if_pos rfl]
    exact e
  · have e := first_only K Y (fun d t => (cover d).mpr (.inr t)) u right
    have v : r (r u.val) = x := by rw [e,rb]
    have endpt := (j.unique (.skip ok (.hit (v.symm ▸ hx)))).trans v
    rw [endpt,if_pos rfl]
    exact e

/-- Reconstruction using one marked surviving dart. The second target
is calculated by walking 6-k steps along the smaller face. The list l
orders the interior of the deleted path. The other row is its flipped
reverse. No turn on the full set is used as an input to the formula. -/
theorem hex_restore {M : MapData} (K : Keep M)
    (iv : ∀ d, M.flip (M.flip d) = d)
    (t : Perm (Subtype K.S)) (x : Subtype K.S)
    (a b : Dart M) (l : List (Dart M))
    (hk : 3 ≤ l.length + 2 ∧ l.length + 2 ≤ 5)
    (cover : ∀ d, ¬ K.S d ↔ d ∈ a :: (l ++ [M.flip b]) ∨
      d ∈ b :: (l.reverse.map M.flip ++ [M.flip a]))
    (fresh : let y := ((t * M.flip.subtypePerm K.stable) ^ (6-(l.length+2))) x
             (((a :: (l ++ [M.flip b])) ++ [x.val]) ++
              ((b :: (l.reverse.map M.flip ++ [M.flip a])) ++ [y.val])).Nodup) :
    let y := ((t * M.flip.subtypePerm K.stable) ^ (6-(l.length+2))) x
    (l.length+2) + (6-(l.length+2)) = 6 ∧
    ∃! r : Perm (Dart M), Trace.cut r K.S = t ∧
      Runs (r * M.flip) (a :: (l ++ [M.flip b])) x.val ∧
      Runs (r * M.flip) (b :: (l.reverse.map M.flip ++ [M.flip a])) y.val ∧
      ∀ u : Subtype K.S,
        r u.val = if (t u).val = x.val then b else if (t u).val = y.val then a else (t u).val := by
  let y := ((t * M.flip.subtypePerm K.stable) ^ (6-(l.length+2))) x
  have ne : x.val ≠ y.val := (List.nodup_append.mp fresh).2.2 _ (by simp) _ (by simp [y])
  obtain ⟨r,⟨ct,X,Y⟩,uniq⟩ := two_chains K iv _ _ x.val y.val cover fresh t
  refine ⟨by omega,r,⟨ct,X,Y,?_⟩,?_⟩
  · intro u
    have e := exchange K iv r a b _ _ l _ x.property y.property ne cover X Y u
    rw [ct] at e
    exact e
  · rintro s ⟨cs,U,V,_⟩
    exact uniq s ⟨cs,U,V⟩
end Surgery
end

section
/- Detour -/
open OMA.S_oeis_a197988 Equiv.Perm Relation
namespace Disk
abbrev D (M : MapData) := Fin M.size
abbrev Connected (M : MapData) := ∀ d e, ReflTransGen (adjacent M) d e
abbrev Stable (M : MapData) := ∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
    ReflTransGen (avoiding M v) d e
abbrev SimpleFaces (M : MapData) :=
  ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d=e
variable {M : MapData}

theorem next (x : D M) : M.turn.SameCycle (M.flip x) (face M x) :=
  sameCycle_apply_right.mpr SameCycle.rfl

/- Start with the edge leaving the forbidden vertex. Going around the
face, any later visit to that vertex must be via the same dart. -/
theorem bypass (simple : SimpleFaces M)
    {v a x : D M} (va : M.turn.SameCycle v a) (f : (face M).SameCycle a x)
    (vx : ¬ M.turn.SameCycle v x) :
    ReflTransGen (avoiding M v) (M.flip a) x := by
  obtain ⟨i,lo,hi,rfl⟩ := SameCycle.exists_pow_eq _ f
  clear f lo hi
  induction i with
  | zero => exact (vx va).elim
  | succ i ih =>
    rw [pow_succ',mul_apply] at vx ⊢
    let y := ((face M)^i) a
    have step : M.turn.SameCycle (M.flip y) (face M y) := next y
    have hy : ¬ M.turn.SameCycle v (M.flip y) := fun h => vx (h.trans step)
    refine ReflTransGen.tail ?_ ⟨hy,vx,.inl step⟩
    by_cases vy : M.turn.SameCycle v y
    · have e : a=y := simple a y (sameCycle_pow_right.mpr SameCycle.rfl) (va.symm.trans vy)
      rw [e]
    · exact (ih vy).tail ⟨vy,hy,.inr rfl⟩

theorem around (iv : ∀ x, M.flip (M.flip x)=x) (simple : SimpleFaces M)
    (loop : ∀ x, ¬ M.turn.SameCycle x (M.flip x)) {v a x : D M}
    (va : M.turn.SameCycle v a) (vx : M.turn.SameCycle v x) :
    ReflTransGen (avoiding M v) (M.flip a) (M.flip x) := by
  obtain ⟨i,lo,hi,rfl⟩ := SameCycle.exists_pow_eq _ (vx.symm.trans va)
  clear va lo hi
  induction i with
  | zero => exact .refl
  | succ i ih =>
    rw [pow_succ',mul_apply]
    let y := (M.turn^i) x
    have h : M.turn.SameCycle v y := sameCycle_pow_right.mpr vx
    have e : face M (M.flip y) = M.turn y := by rw [face,mul_apply,iv]
    have f : (face M).SameCycle (M.turn y) (M.flip y) := by
      rw [←e]; exact (sameCycle_apply_right.mpr SameCycle.rfl).symm
    exact (bypass simple (sameCycle_apply_right.mpr h) f
      (fun k => loop y (h.symm.trans k))).trans ih

/- Two-connectivity is automatic. No orientable-surface theorem,
degree, Euler condition or boundary word is needed. -/
theorem twoConnected (iv : ∀ x, M.flip (M.flip x)=x)
    (loop : ∀ x, ¬ M.turn.SameCycle x (M.flip x))
    (conn : Connected M) (simple : SimpleFaces M) : Stable M := by
  classical
  intro v d e hd he
  let q (x : D M) := if M.turn.SameCycle v x then M.flip x else x
  have run {x y : D M} (w : ReflTransGen (adjacent M) x y) :
      ReflTransGen (avoiding M v) (q x) (q y) := by
    induction w with
    | refl => exact .refl
    | @tail s t _ st ih =>
      apply ih.trans
      dsimp only [q]
      rcases st with k|rfl
      · by_cases a : M.turn.SameCycle v s
        · rw [if_pos a,if_pos (a.trans k)]
          exact around iv simple loop a (a.trans k)
        · have b : ¬ M.turn.SameCycle v t := fun h => a (h.trans k.symm)
          rw [if_neg a,if_neg b]
          exact .single ⟨a,b,.inl k⟩
      · rw [iv]
        by_cases a : M.turn.SameCycle v s
        · have b : ¬ M.turn.SameCycle v (M.flip s) := fun h => loop s (a.symm.trans h)
          rw [if_pos a,if_neg b]
        · rw [if_neg a]
          split
          · exact .refl
          · rename_i h; exact .single ⟨a,h,.inr rfl⟩
  simpa only [q,if_neg hd,if_neg he] using run (conn d e)
end Disk
end

section
/- Faces -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Relation
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
/- No planarity, connectivity or cut-vertex condition is imposed on
the result of the surgery. -/
structure Bare (M : MapData) (K : Keep M) (f : D M) (A : Finset (D M)) : Prop where
  localData : Local M
  arc : Arc M f A
  inner : f ∉ outside M
  keep : ∀ d, K.S d ↔ ¬ ErasedDart M A d

structure Cut (M : MapData) (K : Keep M) (f : D M) (A : Finset (D M)) : Prop extends Bare M K f A where
  contact : ∀ x ∈ orbit (face M) f, OnRim M x → x ∈ vertices M A



def zone (M : MapData) (f x : D M) :=
  (face M).SameCycle f x ∨ (face M).SameCycle M.root x
variable {x y z : D M}

theorem zone_right (e : (face M).SameCycle x y) (a : zone M f x) : zone M f y :=
  a.imp (fun h => h.trans e) (fun h => h.trans e)

theorem atEdge (c : Bare M K f A) (h : ErasedDart M A x) : zone M f x := by
  rcases h with h|h
  · exact .inl (orb.mp (c.arc.sub h))
  · have k := c.arc.shared _ h
    unfold Shared at k; rw [c.localData.inv] at k
    exact .inr (orb.mp k)

theorem paired (c : Bare M K f A) (h : ErasedDart M A x) : ErasedDart M A (M.flip x) := by
  unfold ErasedDart; rw [c.localData.inv]; exact Or.symm h

theorem smallToOld (c : Bare M K f A) {u v : D K.small} (h : (face K.small).SameCycle u v) :
    (face M).SameCycle (K.old u) (K.old v) ∨ (zone M f (K.old u) ∧ zone M f (K.old v)) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .inl SameCycle.rfl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    let w := ((face K.small)^n) u
    by_cases g : ErasedDart M A (face M (K.old w))
    · have g₁ := zone_right (step _ _).symm (atEdge c g)
      have g₂ := zone_right (step _ _) (atEdge c (paired c g))
      change _ ∨ (_ ∧ zone M f (K.old (face K.small w)))
      right
      rw [splice c.localData c.arc K c.keep w g]
      exact ⟨ih.elim (fun h => zone_right h.symm g₁) And.left,g₂⟩
    · have e := K.follow w ((c.keep _).mpr g)
      have v : (face M).SameCycle (K.old w) (K.old (face K.small w)) := by
        rw [e]; exact step _ _
      exact ih.imp (fun h => h.trans v) (fun h => ⟨h.1,zone_right v h.2⟩)

theorem safe (c : Bare M K f A) (u : D K.small) : ¬ ErasedDart M A (K.old u) :=
  (c.keep _).mp (K.e.symm u).property

theorem disjoint (c : Cut M K f A) {u v : D K.small}
    (hu : (face M).SameCycle f (K.old u)) (hv : (face M).SameCycle M.root (K.old v))
    (h : M.turn.SameCycle (K.old u) (K.old v)) : False := by
  have k := c.contact _ (orb.mpr hu) ⟨_,orb.mpr hv,h⟩
  rcases (vert _).mp k with a|a
  · exact safe c.toBare u (.inl a)
  · let d := (face M).symm (K.old u)
    have he : (face M).SameCycle M.root (M.flip d) := orb.mp (c.arc.shared _ a)
    have he' : M.turn.SameCycle (M.flip d) (K.old u) := by
      simpa only [d,Equiv.apply_symm_apply] using tailFlip d
    have eq := c.localData.faceSimple _ _ (he.symm.trans hv) (he'.trans h)
    exact safe c.toBare v (.inr (by rw [← eq,c.localData.inv]; exact a))

theorem simpleAfter (c : Cut M K f A) : SimpleFaces K.small := by
  intro u v h k
  rw [K.vertex] at k
  apply K.inj
  rcases smallToOld c.toBare h with e|⟨a|a,b|b⟩
  · exact c.localData.faceSimple _ _ e k
  · exact c.localData.faceSimple _ _ (a.symm.trans b) k
  · exact (disjoint c a b k).elim
  · exact (disjoint c b a k.symm).elim
  · exact c.localData.faceSimple _ _ (a.symm.trans b) k

theorem guarded {w : List ℕ} (p : IsPatch w M) (a : Arc M f A) (big : 3 ≤ A.card)
    (inner : f ∉ outside M) {s : D M} (hs : s ∈ vertices M A) (g : Guard M s)
    (kept : ∀ d, K.S d ↔ ¬ ErasedDart M A d) : Cut M K f A :=
  ⟨⟨local_of_patch p,a,inner,kept⟩,fun _ hx => (patch_intersection p a big inner hs g hx).2.mp⟩
end Disk
end

section
/- Merge -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Relation
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
/-- The erased interval has a single start and a single end. -/
structure Interval (M : MapData) (A : Finset (D M)) : Prop where
  first : ∀ x ∈ A, (face M).symm x ∉ A → ∀ y ∈ A, (face M).symm y ∉ A → x=y
  last : ∀ x ∈ A, face M x ∉ A → ∀ y ∈ A, face M y ∉ A → x=y

def Bad (K : Keep M) (x : D K.small) := ¬ K.S (face M (K.old x))
variable {x y : D K.small}
theorem fromOut (c : Bare M K f A) {u : D M} (h : M.flip u ∈ A) :
    (face M).SameCycle M.root u := by
  have g := c.arc.shared _ h
  unfold Shared at g
  rw [c.localData.inv] at g
  exact orb.mp g
theorem separate (c : Bare M K f A) {u v : D M} (a : u ∈ A) (b : M.flip v ∈ A)
    (k : (face M).SameCycle u v) : False :=
  c.inner (orb.mpr ((fromOut c b).trans ((orb.mp (c.arc.sub a)).trans k).symm))

theorem endOutside (c : Bare M K f A)
    (b : M.flip (face M (K.old x)) ∈ A) :
    face M (M.flip (face M (K.old x))) ∉ A := by
  intro h
  let u := M.flip (face M (K.old x))
  have t : M.turn.SameCycle (M.flip u) (M.turn (face M u)) :=
    (tailFlip u).trans (step _ _)
  have k := c.localData.faceSimple _ _ ((orb.mp (c.arc.shared _ b)).symm.trans
    (orb.mp ((c.localData.shared_iff _).mp (c.arc.shared _ h)))) t
  have e : K.old x = M.flip (face M u) := by
    apply (face M).injective
    rw [face,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,c.localData.inv]
    have d : M.flip u = face M (K.old x) := c.localData.inv _
    exact d.symm.trans k
  exact safe c x (.inr (by rw [e,c.localData.inv]; exact h))

theorem uniqueBad (c : Bare M K f A) (a : Interval M A)
    (h : (face M).SameCycle (K.old x) (K.old y)) (bx : Bad K x) (by' : Bad K y) : x=y := by
  have p : ErasedDart M A (face M (K.old x)) := by
    by_contra k; exact bx ((c.keep _).mpr k)
  have q : ErasedDart M A (face M (K.old y)) := by
    by_contra k; exact by' ((c.keep _).mpr k)
  have k := (step _ _).symm.trans (h.trans (step _ _))
  apply K.inj; apply (face M).injective
  rcases p with p|p <;> rcases q with q|q
  · apply a.first _ p _ _ q
    · rw [Equiv.symm_apply_apply]; exact fun e => safe c y (.inl e)
    · rw [Equiv.symm_apply_apply]; exact fun e => safe c x (.inl e)
  · exact (separate c p q k).elim
  · exact (separate c q p k.symm).elim
  · exact M.flip.injective (a.last _ p (endOutside c p) _ q (endOutside c q))

/-- Follow a surviving stretch of an old face until a designated dart
or a break. The destination need not itself be retained. -/
theorem followUntil {d : D M} (h : (face M).SameCycle (K.old x) d) :
    ∃ y, (face K.small).SameCycle x y ∧ (face M).SameCycle (K.old x) (K.old y) ∧
       (K.old y=d ∨ Bad K y) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨x,SameCycle.rfl,SameCycle.rfl,.inl rfl⟩
  | succ n ih =>
    rw [pow_succ',mul_apply]
    obtain ⟨y,e,p,t⟩ := ih
    by_cases b : Bad K y
    · exact ⟨y,e,p,.inr b⟩
    have u := K.follow y (not_not.mp b)
    refine ⟨face K.small y,e.trans (step _ _),?_, .inl ?_⟩
    · rw [u]; exact p.trans (step _ _)
    · rw [u,t.resolve_right b]

theorem oldToSmall (c : Bare M K f A) (a : Interval M A)
    (h : (face M).SameCycle (K.old x) (K.old y)) : (face K.small).SameCycle x y := by
  obtain ⟨u,ex,fx,eu|bu⟩ := followUntil h
  · exact (K.inj eu) ▸ ex
  obtain ⟨v,ey,fy,ev|bv⟩ := followUntil h.symm
  · exact ((K.inj ev) ▸ ey.symm : (face K.small).SameCycle x y)
  have eq := uniqueBad c a (fx.symm.trans (h.trans fy)) bu bv
  exact ex.trans (eq ▸ ey.symm)

theorem oldExists {d : D M} (s : K.S d) : ∃ x, K.old x=d := by
  refine ⟨K.e ⟨d,s⟩,?_⟩
  change (K.e.symm (K.e ⟨d,s⟩)).val=d
  rw [Equiv.symm_apply_apply]

theorem cross (c : Bare M K f A) :
    ∃ x, (face M).SameCycle f (K.old x) ∧
      (face M).SameCycle M.root (K.old (face K.small x)) := by
  obtain ⟨z,hz,e⟩ := c.arc.stop
  have h := (orb.mp (c.arc.sub hz)).trans (step _ _)
  have ks : K.S (face M z) := (c.keep _).mpr (by
    rintro (l|l)
    · exact e l
    · exact separate c hz l (step _ _))
  obtain ⟨v,hv⟩ := oldExists ks
  have j := h.trans (hv.symm.sameCycle _)
  obtain ⟨u,_,r,t⟩ := followUntil (j.symm.trans (orb.mp (c.arc.sub hz)))
  have bb : Bad K u := t.resolve_left (fun b => safe c u (.inl (b.symm ▸ hz)))
  have g : ErasedDart M A (face M (K.old u)) := by by_contra k; exact bb ((c.keep _).mpr k)
  refine ⟨u,j.trans r,?_⟩
  rw [splice c.localData c.arc K c.keep u g]
  rcases g with g|g
  · exact (orb.mp (c.arc.shared _ g)).trans (step _ _)
  · exact (separate c hz g ((orb.mp (c.arc.sub hz)).symm.trans
      ((j.trans r).trans (step _ _)))).elim

theorem merged (c : Bare M K f A) (a : Interval M A)
    (p : zone M f (K.old x)) (q : zone M f (K.old y)) :
    (face K.small).SameCycle x y := by
  obtain ⟨u,i,o⟩ := cross c
  have all {v : D K.small} (k : zone M f (K.old v)) : (face K.small).SameCycle u v := by
    rcases k with k|k
    · exact oldToSmall c a (i.symm.trans k)
    · exact (step _ _).trans (oldToSmall c a (o.symm.trans k))
  exact (all p).symm.trans (all q)

theorem faceCriterion (c : Bare M K f A) (a : Interval M A) :
    (face K.small).SameCycle x y ↔ (face M).SameCycle (K.old x) (K.old y) ∨
      (zone M f (K.old x) ∧ zone M f (K.old y)) :=
  ⟨smallToOld c,fun h => h.elim (oldToSmall c a) (fun t => merged c a t.1 t.2)⟩
end Disk
end

section
/- Connect -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Relation
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}

theorem facialWalk {x y : D M} (h : (face M).SameCycle x y) :
    ReflTransGen (adjacent M) x y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact (ih.tail (.inr rfl)).tail (.inl (tailFlip _))

/- Collapse all erased darts to one surviving dart on the merged
face. A step of the old walk becomes a walk, not necessarily one step. -/
theorem connectedAfter (c : Cut M K f A) (a : Interval M A)
    (conn : Connected M) : Connected K.small := by
  classical
  obtain ⟨u,g,_⟩ := cross c.toBare
  let q (d : D M) := if e : K.S d then (oldExists e).choose else u
  have keep {d : D M} (e : K.S d) : K.old (q d)=d := by
    unfold q; rw [dif_pos e]; exact (oldExists e).choose_spec
  have drop {d : D M} (e : ¬K.S d) : q d=u := by unfold q; rw [dif_neg e]
  have bad {d : D M} (e : ¬K.S d) : zone M f d := by
    apply atEdge c.toBare
    by_contra h; exact e ((c.keep d).mpr h)
  have carry {d : D M} (h : zone M f d) : zone M f (K.old (q d)) := by
    by_cases e : K.S d
    · rwa [keep e]
    · rw [drop e]; exact .inl g
  have facewalk {d e : D M} (h : (face M).SameCycle d e) :
      ReflTransGen (adjacent K.small) (q d) (q e) := by
    apply facialWalk
    by_cases j : K.S d ∧ K.S e
    · apply oldToSmall c.toBare a; rwa [keep j.1,keep j.2]
    · have v : zone M f d := by
        by_cases k : K.S d
        · exact zone_right h.symm (bad (fun l => j ⟨k,l⟩))
        · exact bad k
      exact merged c.toBare a (carry v) (carry (zone_right h v))
  have edgewalk (d : D M) : ReflTransGen (adjacent K.small) (q d) (q (M.flip d)) := by
    by_cases e : K.S d
    · refine .single (.inr (K.inj ?_))
      rw [K.flip,keep e,keep ((K.stable _).mpr e)]
    · rw [drop e,drop (fun m => e ((K.stable d).mp m))]
  have vertexwalk {d e : D M} (h : M.turn.SameCycle d e) :
      ReflTransGen (adjacent K.small) (q d) (q e) := by
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [pow_succ',mul_apply]
      refine (ih.trans (edgewalk _)).trans (facewalk ?_)
      have e := step (face M) (M.flip ((M.turn^n) d))
      rwa [face,mul_apply,c.localData.inv] at e
  have walk {d e : D M} (h : ReflTransGen (adjacent M) d e) :
      ReflTransGen (adjacent K.small) (q d) (q e) := by
    induction h with
    | refl => exact .refl
    | tail _ k ih =>
      rcases k with k|rfl
      · exact ih.trans (vertexwalk k)
      · exact ih.trans (edgewalk _)
  have fixed (x : D K.small) : q (K.old x)=x := K.inj (keep (K.e.symm x).property)
  intro x y
  simpa only [fixed] using walk (conn (K.old x) (K.old y))

theorem stableAfter (c : Cut M K f A) (a : Interval M A)
    (conn : Connected M) : Stable K.small := by
  apply twoConnected _ _ (connectedAfter c a conn) (simpleAfter c)
  · intro x
    apply K.inj; rw [K.flip,K.flip,c.localData.inv]
  · intro x
    rw [K.vertex,K.flip]
    exact c.localData.loop _

/-- The output has all the connectivity and simplicity requirements
of IsPatch. This statement intentionally does not assert a rim pentagon
on the output disk. -/
theorem patchCut {w : List ℕ} (p : IsPatch w M) (a : Arc M f A) (big : 3 ≤ A.card)
    (inner : f ∉ outside M) {s : D M} (hs : s ∈ vertices M A) (g : Guard M s)
    (kept : ∀ d, K.S d ↔ ¬ ErasedDart M A d) (i : Interval M A) :
    Connected K.small ∧ SimpleFaces K.small ∧ Stable K.small ∧
    (∀ d, K.small.flip (K.small.flip d) = d ∧ K.small.flip d ≠ d) ∧
    (∀ d, ¬ K.small.turn.SameCycle d (K.small.flip d)) ∧
    (∀ d e, K.small.turn.SameCycle d e →
      K.small.turn.SameCycle (K.small.flip d) (K.small.flip e) → d = e) := by
  have c := guarded p a big inner hs g kept
  exact ⟨connectedAfter c i p.2.2.2.1, simpleAfter c, stableAfter c i p.2.2.2.1, K.simple p⟩
end Disk
end

section
/- Inside -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : Equiv.Perm (D M)} {x y : D M}
theorem memOrb {k : ℕ} (r : Equiv.Perm (Fin k)) (x : Fin k) : x ∈ orbit r x :=
  orb.mpr SameCycle.rfl
theorem eqOrb {k : ℕ} {r : Equiv.Perm (Fin k)} {u v : Fin k} :
    orbit r u = orbit r v ↔ r.SameCycle u v :=
  ⟨fun e => orb.mp (e.symm ▸ memOrb r v : v ∈ orbit r u),sameOrb⟩
theorem memOrbs {k : ℕ} (r : Equiv.Perm (Fin k)) (x : Fin k) :
    orbit r x ∈ orbits r := mem_image.mpr ⟨x,mem_univ _,rfl⟩
theorem interior (M : MapData) (x : D M) :
    orbit (face M) x ∈ inside M ↔ x ∉ outside M := by
  rw [inside,mem_erase,and_iff_left (memOrbs _ _),ne_eq,eq_comm,outside,eqOrb,orb]
theorem inZone (x : D M) :
    orbit (face M) x ∈ (inside M).erase (orbit (face M) f) ↔ ¬zone M f x := by
  rw [mem_erase,interior,ne_eq,eq_comm,eqOrb,outside,orb,zone,not_or]

/- Choose any dart in the merged face as exterior witness. -/
def Rooted (K : Keep M) (f : D M) := zone M f (K.old K.small.root)
theorem outsideAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (d : D K.small) : d ∈ outside K.small ↔ zone M f (K.old d) := by
  rw [outside,orb,faceCriterion c.toBare i]
  exact ⟨fun h => h.elim (fun k => zone_right k r) And.right,fun k => .inr ⟨r,k⟩⟩
theorem free (c : Cut M K f A) (e : ¬zone M f x) : K.S x := by
  exact (c.keep _).mpr (fun v => e (atEdge c.toBare v))

theorem imageFace (c : Cut M K f A) (i : Interval M A)
    {d : D K.small} (h : ¬zone M f (K.old d)) :
    (orbit (face K.small) d).image K.old = orbit (face M) (K.old d) := by
  ext y
  rw [mem_image,orb]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (smallToOld c.toBare (orb.mp hu)).resolve_right (fun k => h k.1)
  · intro k
    obtain ⟨u,rfl⟩ := oldExists (free c (fun e => h (zone_right k.symm e)))
    exact ⟨u,orb.mpr (oldToSmall c.toBare i k),rfl⟩

theorem mapInside (c : Cut M K f A) (i : Interval M A) (r : Rooted K f) :
    (inside K.small).image (Finset.image K.old) = (inside M).erase (orbit (face M) f) := by
  ext B
  rw [mem_image]
  constructor
  · rintro ⟨C,h,rfl⟩
    obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    have g := (interior _ _).mp h
    rw [outsideAfter c i r] at g
    rw [imageFace c i g,inZone]
    exact g
  · intro h
    obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_erase.mp (mem_erase.mp h).2).2
    have g := (inZone _).mp h
    obtain ⟨u,rfl⟩ := oldExists (free c g)
    refine ⟨orbit (face K.small) u,?_,imageFace c i g⟩
    rwa [interior,outsideAfter c i r]

theorem cardPush (K : Keep M) (s : Finset (Finset (D K.small))) :
    (s.image (Finset.image K.old)).card=s.card :=
  card_image_of_injective _ (Finset.image_injective K.inj)

theorem faceCount (c : Cut M K f A) (i : Interval M A) (r : Rooted K f) :
    (orbits (face K.small)).card + 1 = (orbits (face M)).card := by
  have e := cardPush K (inside K.small)
  rw [mapInside c i r] at e
  have h := card_erase_add_one ((interior M f).mpr c.inner)
  have a : (inside M).card+1=(orbits (face M)).card := card_erase_add_one (memOrbs _ _)
  have b : (inside K.small).card+1=(orbits (face K.small)).card := card_erase_add_one (memOrbs _ _)
  omega

theorem insideSizes (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (h : ∀ s ∈ inside M, s.card=5 ∨ s.card=6) :
    ∀ s ∈ inside K.small, s.card=5 ∨ s.card=6 := by
  intro s hs
  have e := mem_image_of_mem (Finset.image K.old) hs
  rw [mapInside c i r] at e
  have v := h _ (mem_erase.mp e).2
  rwa [card_image_of_injective _ K.inj] at v

theorem pentCount (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (hex : (orbit (face M) f).card=6) :
    ((inside K.small).filter (fun s => s.card=5)).card =
    ((inside M).filter (fun s => s.card=5)).card := by
  have e : ((inside K.small).filter (fun s => s.card=5)).image (Finset.image K.old) =
      (inside M).filter (fun s => s.card=5) := by
    ext s
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,b⟩ := mem_filter.mp ht
      have k := mem_image_of_mem (Finset.image K.old) a
      rw [mapInside c i r] at k
      exact ⟨(mem_erase.mp k).2,(card_image_of_injective _ K.inj).trans b⟩
    · rintro ⟨a,b⟩
      have k : s ∈ (inside M).erase (orbit (face M) f) :=
        mem_erase.mpr ⟨by intro t; rw [t,hex] at b; contradiction,a⟩
      rw [←mapInside c i r] at k
      obtain ⟨t,ht,rfl⟩ := mem_image.mp k
      rw [card_image_of_injective _ K.inj] at b
      exact ⟨t,mem_filter.mpr ⟨ht,b⟩,rfl⟩
  rw [←e,cardPush]
end Disk
end

section
/- Euler -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
theorem darts (c : Cut M K f A) : K.small.size+2*A.card=M.size := by
  let U := A ∪ A.image M.flip
  have mem (x : D M) : x ∈ U ↔ ErasedDart M A x := by
    simp only [U,mem_union,mem_image,ErasedDart]
    exact or_congr_right ( ⟨by rintro ⟨y,h,rfl⟩; rwa [c.localData.inv],
      fun h => ⟨_,h,c.localData.inv _⟩⟩)
  have dis : Disjoint A (A.image M.flip) := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨y,g,rfl⟩ := mem_image.mp k
    exact separate c.toBare h (by rw [c.localData.inv]; exact g) SameCycle.rfl
  have hu : U.card=2*A.card := by
    unfold U; rw [card_union_of_disjoint dis,card_image_of_injective _ M.flip.injective,two_mul]
  have h : (univ.image K.old) = univ \ U := by
    ext x
    rw [mem_image,mem_sdiff,and_iff_right (mem_univ _),mem]
    constructor
    · rintro ⟨d,_,rfl⟩; exact safe c.toBare d
    · intro a
      obtain ⟨d,g⟩ := oldExists ((c.keep _).mpr a)
      exact ⟨d,mem_univ _,g⟩
  have result := card_sdiff_add_card_eq_card (subset_univ U)
  rw [←h,hu,card_image_of_injective _ K.inj,card_univ,card_univ,Fintype.card_fin,
    Fintype.card_fin] at result
  exact result

def lost (M : MapData) (A : Finset (D M)) (b : D M) :=
  (A.erase b).image (fun x => orbit M.turn (M.flip x))
noncomputable def live (K : Keep M) := univ.image (fun x => orbit M.turn (K.old x))
variable {b : D M}
theorem liveCount (K : Keep M) : (live K).card = (orbits K.small.turn).card := by
  classical
  let trim (s : Finset (D M)) := univ.filter (fun d => K.old d ∈ s)
  have h (d : D K.small) : trim (orbit M.turn (K.old d)) = orbit K.small.turn d := by
    ext u
    simp only [trim,mem_filter,mem_univ,true_and,orb,K.vertex]
  have im : (live K).image trim = orbits K.small.turn := by
    unfold live orbits
    rw [image_image]; exact image_congr (fun d _ => h d)
  rw [←im,card_image_of_injOn]
  intro u a v b e
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  obtain ⟨y,_,rfl⟩ := mem_image.mp b
  rw [h,h,eqOrb,K.vertex] at e
  exact sameOrb e

theorem lostCount (c : Cut M K f A) (hb : b ∈ A) : (lost M A b).card + 1=A.card := by
  unfold lost
  rw [card_image_of_injOn]
  · exact card_erase_add_one hb
  intro x hx y hy e
  have h := (tailFlip x).symm.trans ((eqOrb.mp e).trans (tailFlip y))
  apply (face M).injective
  exact c.localData.faceSimple _ _
    (((orb.mp (c.arc.sub (mem_erase.mp hx).2)).trans (step _ _)).symm.trans
      ((orb.mp (c.arc.sub (mem_erase.mp hy).2)).trans (step _ _))) h

theorem offArc (c : Cut M K f A) {x : D M}
    (hx : (face M).SameCycle f x) (h : x ∉ A) : K.S x := by
  apply (c.keep _).mpr
  rintro (g|g)
  · exact h g
  · exact c.inner (orb.mpr ((fromOut c.toBare g).trans hx.symm))

theorem verticesSplit (c : Cut M K f A) (endB : face M b ∉ A) :
    orbits M.turn=live K ∪ lost M A b := by
  have live_of {x y : D M} (h : K.S y) (e : M.turn.SameCycle x y) :
      orbit M.turn x ∈ live K := by
    obtain ⟨d,rfl⟩ := oldExists h
    exact mem_image.mpr ⟨d,mem_univ _,sameOrb e.symm⟩
  ext s
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    by_cases k : K.S x
    · exact .inl (live_of k SameCycle.rfl)
    have a : ErasedDart M A x := by by_contra e; exact k ((c.keep _).mpr e)
    rcases a with a|a
    · let y := (face M).symm x
      have e : M.turn.SameCycle (M.flip y) x := by
        simpa only [y,Equiv.apply_symm_apply] using tailFlip y
      by_cases hy : y ∈ A
      · have ne : y≠b := by
          intro g; apply endB; rw [←g]; simpa only [y,Equiv.apply_symm_apply] using a
        exact .inr (mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,hy⟩,sameOrb e⟩)
      · exact .inl (live_of ((K.stable _).mpr (offArc c
          (sameCycle_symm_apply_right.mpr (orb.mp (c.arc.sub a))) hy)) e.symm)
    · by_cases h : face M (M.flip x) ∈ A
      · have ne : M.flip x≠b := fun g => endB (g ▸ h)
        exact .inr (mem_image.mpr ⟨M.flip x,mem_erase.mpr ⟨ne,a⟩,by rw [c.localData.inv]⟩)
      · have e := tailFlip (M.flip x)
        rw [c.localData.inv] at e
        exact .inl (live_of (offArc c ((orb.mp (c.arc.sub a)).trans (step _ _)) h) e)
  · rintro (h|h) <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;> exact memOrbs _ _

theorem noLiveLost (c : Cut M K f A) (i : Interval M A) (hb : b ∈ A)
    (endB : face M b ∉ A) : Disjoint (live K) (lost M A b) := by
  apply disjoint_left.mpr
  intro s h g
  obtain ⟨d,_,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,e⟩ := mem_image.mp g
  obtain ⟨ne,ha⟩ := mem_erase.mp hx
  have t : face M x ∈ A := by by_contra l; exact ne (i.last _ ha l _ hb endB)
  have j := c.localData.joint (c.arc.shared _ ha) (c.arc.shared _ t)
  have k : orbit M.turn (M.flip x) = {M.flip x,face M x} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (memOrb _ _) (singleton_subset_iff.mpr (orb.mpr (tailFlip _)))
    · have d2 : degree M (M.flip x) = 2 := (deg_eq (tailFlip x)).trans j
      rw [card_pair (show M.flip x ≠ face M x from (c.localData.move (M.flip x)).symm)]
      exact le_of_eq d2
  have m := orb.mpr (eqOrb.mp e)
  rw [k,mem_insert,mem_singleton] at m
  apply safe c.toBare d
  rcases m with v|v
  · right; rw [v,c.localData.inv]; exact ha
  · exact .inl (v.symm ▸ t)

theorem vertexCount (c : Cut M K f A) (i : Interval M A) :
    (orbits K.small.turn).card + A.card = (orbits M.turn).card + 1 := by
  obtain ⟨b,hb,v⟩ := c.arc.stop
  rw [verticesSplit c v,card_union_of_disjoint (noLiveLost c i hb v),liveCount,
    Nat.add_assoc,lostCount c hb]

abbrev Euler (M : MapData) :=
  (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2
theorem eulerAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (e : Euler M) : Euler K.small := by
  have dv := vertexCount c i
  have df := faceCount c i r
  have de := darts c
  unfold Euler at *
  omega
end Disk
end

section
/- Degree -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {x y : D M} {d : D K.small}
abbrev Valence (M : MapData) :=
  ∀ v, degree M v = 3 ∨ (degree M v = 2 ∧ OnRim M v)

/-- The maximality of the arc at a bivalent vertex forces both
darts to disappear. -/
theorem bivalent (c : Cut M K f A) (e : ErasedDart M A x) (h : degree M x=2) :
    ErasedDart M A (M.turn x) := by
  rcases e with a|a
  · have p := (c.localData.ofTwo h (step M.turn x) (c.localData.move x).symm).2
    have k : M.flip (M.turn x) = (face M).symm x := by
      apply (face M).injective
      rw [Equiv.apply_symm_apply,face,mul_apply,c.localData.inv,p]
    right; rw [k]; exact c.arc.left _ a h
  · have g : face M (M.flip x) = M.turn x := by rw [face,mul_apply,c.localData.inv]
    left; rw [←g]
    exact c.arc.right _ a (by rw [g,←deg_eq (step _ _)]; exact h)

theorem cubic (c : Cut M K f A) (e : ErasedDart M A x) (k : M.turn.SameCycle x (K.old d)) :
    degree M x=3 := by
  rcases c.localData.deg x with h|h
  · exact h
  have ne : x ≠ K.old d := fun g => safe c.toBare d (g ▸ e)
  have u := (c.localData.ofTwo h k ne).1
  exact (safe c.toBare d (u ▸ bivalent c e h)).elim

theorem onlyOne (c : Cut M K f A) (e : ErasedDart M A x) (g : ErasedDart M A y)
    (k : M.turn.SameCycle x (K.old d)) (t : M.turn.SameCycle x y) : x=y := by
  have three := cubic c e k
  have both {u v : D M} (a : u ∈ A) (b : M.flip v ∈ A) (j : M.turn.SameCycle u v) :
      degree M u=2 := by
    have w := (orb.mp (c.arc.sub b)).trans (step _ _)
    have h : face M (M.flip v) = M.turn v := by rw [face,mul_apply,c.localData.inv]
    rw [h] at w
    have r := c.localData.faceSimple _ _ (w.symm.trans (orb.mp (c.arc.sub a)))
        ((step _ _).symm.trans j.symm)
    have s : face M (M.flip v) = u := h.trans r
    rw [←s]
    exact c.localData.joint (c.arc.shared _ b) (c.arc.shared _ (s.symm ▸ a))
  rcases e with e|e <;> rcases g with g|g
  · exact c.localData.faceSimple _ _ ((orb.mp (c.arc.sub e)).symm.trans (orb.mp (c.arc.sub g))) t
  · have := both e g t; omega
  · have := both g e t.symm; have := deg_eq t; omega
  · exact c.localData.faceSimple _ _ ((fromOut c.toBare e).symm.trans (fromOut c.toBare g)) t

theorem vertexImage (K : Keep M) (d : D K.small) (x : D M) :
    x ∈ (orbit K.small.turn d).image K.old ↔ M.turn.SameCycle (K.old d) x ∧ K.S x := by
  rw [mem_image]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨(K.vertex _ _).mp (orb.mp h),(K.e.symm u).property⟩
  · rintro ⟨h,g⟩
    obtain ⟨u,rfl⟩ := oldExists g
    exact ⟨u,orb.mpr ((K.vertex _ _).mpr h),rfl⟩

theorem atEnd (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (e : ErasedDart M A x) (k : M.turn.SameCycle x (K.old d)) :
    degree M (K.old d)=3 ∧ degree K.small d=2 ∧ OnRim K.small d := by
  have h := cubic c e k
  have k3 := (deg_eq k).symm.trans h
  refine ⟨k3,?_,?_⟩
  · have a : (orbit K.small.turn d).image K.old = (orbit M.turn (K.old d)).erase x := by
      ext y
      rw [vertexImage,mem_erase,orb]
      constructor
      · rintro ⟨t,g⟩
        exact ⟨fun eq => (c.keep _).mp g (eq.symm ▸ e),t⟩
      · rintro ⟨ne,t⟩
        exact ⟨t,(c.keep _).mpr (fun v => ne (onlyOne c e v k (k.trans t)).symm)⟩
    have p := card_erase_add_one (orb.mpr k.symm)
    rw [←a,card_image_of_injective _ K.inj] at p
    unfold degree at *
    omega
  · have u : K.S (M.turn x) := (c.keep _).mpr (fun g =>
      c.localData.move _ (onlyOne c e g k (step _ _)).symm)
    obtain ⟨v,hv⟩ := oldExists u
    refine ⟨v,(outsideAfter c i r _).mpr ?_,(K.vertex _ _).mpr ?_⟩
    · rw [hv]
      have h' := zone_right (step _ _) (atEdge c.toBare (paired c.toBare e))
      rwa [face,mul_apply,c.localData.inv] at h'
    · rw [hv]; exact k.symm.trans (step _ _)

theorem valenceAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (v : Valence M) : Valence K.small := by
  intro d
  by_cases a : ∃ x, ErasedDart M A x ∧ M.turn.SameCycle x (K.old d)
  · obtain ⟨x,e,k⟩ := a
    exact .inr (atEnd c i r e k).2
  have all {x : D M} (t : M.turn.SameCycle (K.old d) x) : K.S x :=
    (c.keep _).mpr (fun g => a ⟨x,g,t.symm⟩)
  have s : (orbit K.small.turn d).image K.old = orbit M.turn (K.old d) := by
    ext x
    rw [vertexImage,orb]; exact ⟨And.left,fun t => ⟨t,all t⟩⟩
  have k := congrArg Finset.card s
  rw [card_image_of_injective _ K.inj] at k
  change degree K.small d = degree M (K.old d) at k
  rw [k]
  rcases v (K.old d) with h|⟨h,y,e,t⟩
  · exact .inl h
  obtain ⟨u,rfl⟩ := oldExists (all t)
  exact .inr ⟨h,u,(outsideAfter c i r u).mpr (.inr (orb.mp e)),(K.vertex _ _).mpr t⟩

theorem enough (h : Local M) : 3 ≤ (orbits M.turn).card := by
  let x := M.root
  let y := M.turn x
  have a : orbit M.turn x ≠ orbit M.turn (M.flip x) := fun e => h.loop _ (eqOrb.mp e)
  have b : orbit M.turn x ≠ orbit M.turn (M.flip y) :=
    fun e => h.loop y ((step _ _).symm.trans (eqOrb.mp e))
  have d : orbit M.turn (M.flip x) ≠ orbit M.turn (M.flip y) :=
    fun e => h.move x (h.simple _ _ (step _ _) (eqOrb.mp e)).symm
  have u := card_le_card (show {orbit M.turn x,orbit M.turn (M.flip x),orbit M.turn (M.flip y)}
      ⊆ orbits M.turn from by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨memOrbs _ _,memOrbs _ _,memOrbs _ _⟩)
  rw [card_insert_of_notMem (by simp [a,b]),card_pair d] at u
  exact u
end Disk
end

section
/- Remove -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)} {p : ℕ} {w : List ℕ}

/-- The intermediate class permits any number of pentagons. The exterior
need not have a pentagon. The output can be fed to the same theorem again. -/
structure Proper (p : ℕ) (M : MapData) : Prop where
  basic : Local M
  conn : Connected M
  euler : Euler M
  valence : Valence M
  sizes : ∀ F ∈ inside M, F.card=5 ∨ F.card=6
  count : ((inside M).filter (fun F => F.card=5)).card=p

def Hit (M : MapData) :=
  ∃ d ∈ outside M, ∃ F ∈ inside M, F.card=5 ∧ M.flip d ∈ F

theorem fromPatch (h : IsPatch w M) : Proper 3 M ∧ Hit M := by
  have b := local_of_patch h
  obtain ⟨_,_,_,g,_,_,e,_,v,t,n,r,_⟩ := h
  exact ⟨⟨b,g,e,v,t,n⟩,r⟩

theorem toPatch (h : Proper 3 M) (r : Hit M) :
    IsPatch (boundaryWord M M.root) M := by
  have b := h.basic
  refine ⟨fun d => ⟨b.inv _,?_⟩,b.loop,b.simple,h.conn,enough b,
    twoConnected b.inv b.loop h.conn b.faceSimple,h.euler,b.faceSimple,
    h.valence,h.sizes,h.count,r,M.root,memOrb _ _,.inl rfl⟩
  intro e; exact b.loop d (e.symm.sameCycle _)

theorem properAfter (h : Proper p M) (c : Cut M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) : Proper p K.small := by
  have v := valenceAfter c i r h.valence
  refine ⟨⟨?_,?_,?_,simpleAfter c,fun d => (v d).imp_right And.left⟩,
    connectedAfter c i h.conn,eulerAfter c i r h.euler,v,insideSizes c i r h.sizes,
    (pentCount c i r hex).trans h.count⟩
  · intro d; apply K.inj; rw [K.flip,K.flip,h.basic.inv]
  · intro d; rw [K.vertex,K.flip]; exact h.basic.loop _
  · intro d e j k; rw [K.vertex,K.flip,K.flip] at k
    exact K.inj (h.basic.simple _ _ ((K.vertex d e).mp j) k)

theorem hitAfter (hit : Hit M) (c : Cut M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) : Hit K.small := by
  obtain ⟨d,hd,F,g,k,z⟩ := hit
  have v : F ∈ (inside M).erase (orbit (face M) f) :=
    mem_erase.mpr ⟨fun t => by rw [t,hex] at k; contradiction,g⟩
  rw [←mapInside c i r] at v
  obtain ⟨G,hG,rfl⟩ := mem_image.mp v
  rw [card_image_of_injective _ K.inj] at k
  obtain ⟨x,hx,ex⟩ := mem_image.mp z
  refine ⟨K.small.flip x,(outsideAfter c i r _).mpr (.inr ?_),G,hG,k,?_⟩
  · rw [K.flip,ex,c.localData.inv]; exact orb.mp hd
  · have eq : K.small.flip (K.small.flip x) = x := by
      apply K.inj; rw [K.flip,K.flip,c.localData.inv]
    rwa [eq]

theorem construct (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    ∃ K : Keep M, Cut M K f A ∧ Rooted K f := by
  obtain ⟨x,hx,k⟩ := a.stop
  have z := (orb.mp (a.sub hx)).trans (step _ _)
  have u : ¬ ErasedDart M A (face M x) := by
    rintro (l|l)
    · exact k l
    · have t := a.shared _ l
      unfold Shared at t; rw [h.basic.inv] at t
      exact inner (orb.mpr ((orb.mp t).trans z.symm))
  let K := number M (fun d => ¬ ErasedDart M A d) (flip_closed h.basic A) ⟨face M x,u⟩
  refine ⟨K,⟨⟨h.basic,a,inner,fun _ => Iff.rfl⟩,?_⟩,?_⟩
  · intro y hy
    exact (a.exact_vertices h.basic big hex.le inner hs g hy).mp
  · unfold Rooted; rw [K.old_root]; exact .inl z

theorem deleteHex (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    ∃ K : Keep M, Cut M K f A ∧ Rooted K f ∧ Proper p K.small ∧ Stable K.small ∧
    (inside K.small).image (Finset.image K.old) = (inside M).erase (orbit (face M) f) ∧
    K.small.size+2*A.card=M.size ∧
    (orbits K.small.turn).card + A.card = (orbits M.turn).card + 1 ∧
    (orbits (face K.small)).card + 1 = (orbits (face M)).card := by
  obtain ⟨K,c,r⟩ := construct h a inner hex big hs g
  exact ⟨K,c,r,properAfter h c i r hex,stableAfter c i h.conn,
    mapInside c i r,darts c,vertexCount c i,faceCount c i r⟩

/-- Genuine output in the original predicate, for the resulting boundary
word. No assumption on K, the smaller map, its planarity or its root. -/
theorem officialDelete (h : IsPatch w M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    ∃ K : Keep M, Cut M K f A ∧ Rooted K f ∧
      IsPatch (boundaryWord K.small K.small.root) K.small ∧
      K.small.size+2*A.card=M.size := by
  obtain ⟨p,rim⟩ := fromPatch h
  obtain ⟨K,c,r,h',_,_,d,_⟩ := deleteHex p a inner hex big i hs g
  exact ⟨K,c,r,toPatch h' (hitAfter rim c i r hex),d⟩
end Disk
end

section
/- Word -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {d : D K.small}

theorem perimeter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f) :
    (outside K.small).card + 2*A.card = (outside M).card + (orbit (face M) f).card := by
  let U := (outside K.small).image K.old
  let V := A ∪ A.image M.flip
  have mem (x : D M) : x ∈ V ↔ ErasedDart M A x := by
    simp only [V,mem_union,mem_image,ErasedDart]
    exact or_congr_right ⟨by rintro ⟨y,h,rfl⟩; rwa [c.localData.inv],
      fun h => ⟨_,h,c.localData.inv _⟩⟩
  have duv : Disjoint U V := by
    apply disjoint_left.mpr
    intro x h e
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact safe c.toBare y ((mem _).mp e)
  have dv : Disjoint A (A.image M.flip) := by
    apply disjoint_left.mpr
    intro x h e
    obtain ⟨y,g,rfl⟩ := mem_image.mp e
    exact separate c.toBare h (by rw [c.localData.inv]; exact g) SameCycle.rfl
  have dz : Disjoint (outside M) (orbit (face M) f) := by
    exact disjoint_left.mpr fun x h k => c.inner (orb.mpr ((orb.mp h).trans (orb.mp k).symm))
  have e : U ∪ V = outside M ∪ orbit (face M) f := by
    ext x
    rw [mem_union,mem,mem_union,or_comm (a := x ∈ outside M),outside,orb,orb]
    change _ ↔ zone M f x
    constructor
    · rintro (k|k)
      · obtain ⟨y,h,rfl⟩ := mem_image.mp k
        exact (outsideAfter c i r y).mp h
      · exact atEdge c.toBare k
    · intro g
      by_cases h : ErasedDart M A x
      · exact .inr h
      obtain ⟨y,rfl⟩ := oldExists ((c.keep _).mpr h)
      exact .inl (mem_image.mpr ⟨_,(outsideAfter c i r y).mpr g,rfl⟩)
  have b := congrArg Finset.card e
  rw [card_union_of_disjoint duv,card_union_of_disjoint dz] at b
  unfold U V at b
  rw [card_image_of_injective _ K.inj,card_union_of_disjoint dv,
      card_image_of_injective _ M.flip.injective,←two_mul] at b
  exact b

theorem previous (c : Cut M K f A) (h : zone M f (K.old d)) :
    ErasedDart M A ((face M).symm (K.old d)) ↔
      ∃ x, ErasedDart M A x ∧ M.turn.SameCycle x (K.old d) := by
  constructor
  · intro e
    exact ⟨_,paired c.toBare e,by simpa using tailFlip ((face M).symm (K.old d))⟩
  · rintro ⟨x,a,t⟩
    rcases h with h|h
    · have b : OnRim M x := by
        rcases a with a|a
        · exact ⟨_,(c.localData.shared_iff _).mp (c.arc.shared _ a),step _ _⟩
        · exact ⟨_,orb.mpr (fromOut c.toBare a),SameCycle.rfl⟩
      obtain ⟨y,j,k⟩ := b
      have e := c.contact _ (orb.mpr h) ⟨_,j,t.symm.trans k⟩
      exact .inl (((vert _).mp e).resolve_left (fun u => safe c.toBare d (.inl u)))
    · rcases a with a|a
      · have u := orb.mp ((c.localData.shared_iff _).mp (c.arc.shared _ a))
        have e := c.localData.faceSimple _ _ (u.symm.trans h) ((step _ _).symm.trans t)
        have k : (face M).symm (K.old d) = M.flip x := by
          apply (face M).injective; rw [Equiv.apply_symm_apply,face,mul_apply,c.localData.inv,e]
        rw [k]; exact paired c.toBare (.inl a)
      · have e := c.localData.faceSimple _ _ ((fromOut c.toBare a).symm.trans h) t
        exact (safe c.toBare d (.inr (e ▸ a))).elim

open scoped Classical in
noncomputable def label (M : MapData) (A : Finset (D M)) (x : D M) :=
  if ErasedDart M A ((face M).symm x) then 2 else degree M x
open scoped Classical in
noncomputable def advance (M : MapData) (A : Finset (D M)) (x : D M) :=
  if ErasedDart M A (face M x) then face M (M.flip (face M x)) else face M x

theorem labelRule (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (h : d ∈ outside K.small) : degree K.small d = label M A (K.old d) := by
  unfold label
  split
  · rename_i k
    obtain ⟨x,e,t⟩ := (previous c ((outsideAfter c i r _).mp h)).mp k
    exact (atEnd c i r e t).2.1
  · rename_i k
    have a : (orbit K.small.turn d).image K.old = orbit M.turn (K.old d) := by
      ext x
      rw [vertexImage,orb]
      exact ⟨And.left,fun t => ⟨t,(c.keep _).mpr fun g =>
        k ((previous c ((outsideAfter c i r _).mp h)).mpr ⟨x,g,t.symm⟩)⟩⟩
    have t := congrArg Finset.card a
    rwa [card_image_of_injective _ K.inj] at t

theorem exposed (h : Proper p M) (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (hx : (face M).SameCycle f (K.old d)) (g : (face M).symm (K.old d) ∉ A) :
    degree K.small d=3 := by
  have a : ¬ OnRim M (K.old d) := by
    intro e
    have b := c.contact _ (orb.mpr hx) e
    exact safe c.toBare d (.inl (((vert _).mp b).resolve_right g))
  have k := (h.valence (K.old d)).resolve_right (fun v => a v.2)
  have j := offArc c (sameCycle_symm_apply_right.mpr hx) g
  rw [labelRule c i r ((outsideAfter c i r _).mpr (.inl hx)),label,if_neg ((c.keep _).mp j),k]

theorem advanceRule (c : Cut M K f A) (d : D K.small) :
    K.old (face K.small d) = advance M A (K.old d) := by
  unfold advance; split
  · exact splice c.localData c.arc K c.keep d (by assumption)
  · exact K.follow d ((c.keep _).mpr (by assumption))

/-- The entire new boundary is computed solely with the original map
and the chosen arc. The starting dart is still in the old numbering. -/
noncomputable def scan (M : MapData) (A : Finset (D M)) (d : D M) : List ℕ :=
  (List.range ((outside M).card+6-2*A.card)).map fun j =>
    label M A ((advance M A)^[j] d)

theorem wordAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (hex : (orbit (face M) f).card=6) (h : d ∈ outside K.small) :
    boundaryWord K.small d = scan M A (K.old d) := by
  have e := perimeter c i r
  rw [hex] at e
  have l : (outside M).card+6-2*A.card=(outside K.small).card := by omega
  unfold boundaryWord scan; rw [l]
  apply List.map_congr_left
  intro j _
  have m : ((face K.small)^j) d ∈ outside K.small :=
    orb.mpr (sameCycle_pow_right.mpr (orb.mp h))
  rw [labelRule c i r m]
  apply congrArg (label M A)
  clear m
  have g (k : ℕ) : K.old (((face K.small)^k) d) = (advance M A)^[k] (K.old d) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',mul_apply,advanceRule c,ih,Function.iterate_succ_apply']
  exact g j
end Disk
end

section
/- Segment -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {x y : D M}

/-- Input-only description of the two surviving stretches. x is the
first non-erased dart of the hexagon. y is the first surviving
dart on the old outside. No new-map data are required. -/
structure Stretches (M : MapData) (A : Finset (D M)) (f x y : D M) : Prop where
  short : A.card<6
  room : A.card<(outside M).card
  here : (face M).SameCycle f x
  back : (face M).symm x ∈ A
  inner : ∀ j < 6-A.card, ¬ ErasedDart M A (((face M)^j) x)
  front : ((face M)^(6-A.card)) x ∈ A
  across : face M (M.flip (((face M)^(6-A.card)) x)) = y
  outer : ∀ j < (outside M).card-A.card, ¬ ErasedDart M A (((face M)^j) y)

theorem straight {l : ℕ} (h : ∀ j < l, ¬ ErasedDart M A (((face M)^j) x))
    (j : ℕ) (hj : j < l) : (advance M A)^[j] x = ((face M)^j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g := h _ hj
    rw [pow_succ',mul_apply] at g
    rw [Function.iterate_succ_apply',ih (by omega),pow_succ',mul_apply,advance,if_neg g]

theorem crossStep (t : Stretches M A f x y) :
    (advance M A)^[6-A.card] x = y := by
  have h := t.short
  have e : 6-A.card=5-A.card+1 := by omega
  have g := t.front
  have a := t.across
  rw [e,pow_succ',mul_apply] at g a
  rw [e,Function.iterate_succ_apply',straight t.inner _ (by omega),advance]
  split
  · exact a
  · rename_i hh; exact (hh (.inl g)).elim


theorem stretchLabel (t : Stretches M A f x y) (h : Proper p M)
    (c : Cut M K f A) (j : ℕ) (hj : j+1<6-A.card) :
    label M A ((advance M A)^[j+1] x) = 3 := by
  have g := t.inner _ hj
  have v := t.inner j (by omega)
  rw [straight t.inner _ hj]
  have d : (face M).SameCycle f (((face M)^(j+1)) x) := sameCycle_pow_right.mpr t.here
  have b : ¬ ErasedDart M A ((face M).symm (((face M)^(j+1)) x)) := by
    rwa [pow_succ',mul_apply,Equiv.symm_apply_apply]
  rw [label,if_neg b]
  rcases h.valence (((face M)^(j+1)) x) with a|a
  · exact a
  have u := c.contact _ (orb.mpr d) a.2
  exact (b (.inl (((vert _).mp u).resolve_left (fun k => g (.inl k))))).elim

theorem outsideLabel (t : Stretches M A f x y)
    (j : ℕ) (hj : j+1<(outside M).card-A.card) :
    label M A ((advance M A)^[j+1] y) = degree M (((face M)^(j+1)) y) := by
  rw [straight t.outer _ hj,label,if_neg]
  rw [pow_succ',mul_apply,Equiv.symm_apply_apply]
  exact t.outer j (by omega)

def replacement (M : MapData) (k : ℕ) (y : D M) :=
  (2 :: List.replicate (5-k) 3) ++
    (2 :: ((boundaryWord M y).take ((outside M).card-k)).drop 1)

/-- The interface has new endpoints of degree two, and exactly
5-k new cubic positions between them. The other labels stay put. -/
theorem readStrip (t : Stretches M A f x y) (h : Proper p M) (c : Cut M K f A) :
    scan M A x = replacement M A.card y := by
  have h₁ := t.short
  have h₂ := t.room
  have e : (outside M).card+6-2*A.card=(6-A.card)+((outside M).card-A.card) := by omega
  have u : 6-A.card=5-A.card+1 := by omega
  have v : (outside M).card-A.card=((outside M).card-A.card-1)+1 := by omega
  unfold scan replacement boundaryWord
  rw [e,List.range_add,List.map_append,List.map_map,←List.map_take,List.take_range,
    Nat.min_eq_left (Nat.sub_le _ _)]
  apply congrArg₂ List.append
  · rw [u,List.range_succ_eq_map,List.map_cons,List.map_map]
    apply congrArg₂ List.cons
    · exact if_pos (.inl t.back : ErasedDart M A _)
    · have eq : (fun j => label M A ((advance M A)^[j] x)) ∘ Nat.succ =
          (fun j : ℕ => label M A ((advance M A)^[j+1] x)) := rfl
      rw [eq]
      calc
        _ = (List.range (5-A.card)).map (fun _ => 3) := by
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          exact stretchLabel t h c _ (by omega)
        _ = _ := by rw [List.map_const',List.length_range]
  · rw [v,List.range_succ_eq_map,List.map_cons,List.map_cons,List.drop_one,List.tail_cons,
        List.map_map,List.map_map]
    apply congrArg₂ List.cons
    · simp only [Function.comp_apply,add_zero,crossStep t]
      have a : M.flip ((face M).symm y) ∈ A := by
        rw [←t.across,Equiv.symm_apply_apply,c.localData.inv]; exact t.front
      exact if_pos (.inr a : ErasedDart M A _)
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply,add_comm (6-A.card),Function.iterate_add_apply,crossStep t]
      exact outsideLabel t j (by omega)
end Disk
end

section
/- Gap -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
theorem gap {k : ℕ} {P : Equiv.Perm (Fin k)} {d x : Fin k} {S : Finset (Fin k)}
    (u : S ⊆ orbit P d) (v : P.SameCycle d x) (b : P.symm x ∈ S)
    (h : x ∉ S) (w : ∀ y ∈ S, P y ∉ S → P y=x) :
    S.card < (orbit P d).card ∧
    (∀ j < (orbit P d).card-S.card, ((P^j) x) ∉ S) ∧
    (P^((orbit P d).card-S.card)) x ∈ S := by
  have ex : ∃ i : ℕ, (P^i) x ∈ S := by
    obtain ⟨i,e⟩ := (v.symm.trans (orb.mp (u b))).exists_nat_pow_eq
    exact ⟨i,e.symm ▸ b⟩
  let n := Nat.find ex
  have hit : (P^n) x ∈ S := Nat.find_spec ex
  have min' {j : ℕ} (hj : j < n) : (P^j) x ∉ S := Nat.find_min ex hj
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e,pow_zero,one_apply] at hit; contradiction
  have cover (i : ℕ) (g : (P^i) x ∉ S) : ∃ j, j < n ∧ (P^j) x=(P^i) x := by
    induction i with
    | zero => exact ⟨0,pos,rfl⟩
    | succ i ih =>
      rw [pow_succ',mul_apply] at g ⊢
      by_cases a : (P^i) x ∈ S
      · exact ⟨0,pos,(w _ a g).symm⟩
      obtain ⟨j,hj,e⟩ := ih a
      have ne : j+1≠n := by
        intro t
        rw [←t,pow_succ',mul_apply,e] at hit
        contradiction
      exact ⟨j+1,by omega,by rw [pow_succ',mul_apply,e]⟩
  have inj {i j : ℕ} (eq : (P^i) x=(P^j) x) (hj : j < n) (q : i < j) : False := by
    obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le' hj.le
    rw [el,pow_add,mul_apply,←eq,←mul_apply,←pow_add] at hit
    exact min' (by omega) hit
  have count : ((orbit P d) \ S).card=n := by
    apply card_eq_of_bijective (fun i _ => (P^i) x)
    · intro y hy
      obtain ⟨a,g⟩ := mem_sdiff.mp hy
      obtain ⟨i,rfl⟩ := (v.symm.trans (orb.mp a)).exists_nat_pow_eq
      obtain ⟨j,t,e⟩ := cover i g; exact ⟨j,t,e⟩
    · exact fun j t => mem_sdiff.mpr ⟨orb.mpr (sameCycle_pow_right.mpr v),min' t⟩
    · intro i j a b e
      exact le_antisymm (le_of_not_gt (inj e.symm a)) (le_of_not_gt (inj e b))
  rw [card_sdiff_of_subset u] at count
  rw [count]
  exact ⟨by omega,fun _ t => min' t,hit⟩
end Disk
end

section
/- Stretch -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {x y z : D M}
theorem reverseBlock (c : Cut M K f A) (a : z ∈ A) :
    face M (M.flip z) ∈ A.image M.flip ↔ (face M).symm z ∈ A := by
  rw [mem_image]
  have g : face M (M.flip z)=M.turn z := by rw [face,mul_apply,c.localData.inv]
  rw [g]
  constructor
  · rintro ⟨u,h,k⟩
    have v : M.turn.SameCycle (face M u) z := by
      have l := tailFlip u
      rw [k] at l
      exact l.symm.trans (step _ _).symm
    have e := c.localData.faceSimple _ _
      (((orb.mp (c.arc.sub h)).trans (step _ _)).symm.trans (orb.mp (c.arc.sub a))) v
    rwa [←e,Equiv.symm_apply_apply]
  · intro e
    have t := tailFlip ((face M).symm z)
    rw [Equiv.apply_symm_apply] at t
    exact ⟨_,e,c.localData.faceSimple _ _
      ((orb.mp (c.arc.shared _ e)).symm.trans (orb.mp ((c.localData.shared_iff _).mp
        (c.arc.shared _ a)))) (t.trans (step _ _))⟩

theorem stretches (c : Cut M K f A) (i : Interval M A) (hex : (orbit (face M) f).card=6) :
    ∃ x y, Stretches M A f x y := by
  obtain ⟨b,hb,hx⟩ := c.arc.stop
  let x := face M b
  have vx := (orb.mp (c.arc.sub hb)).trans (step _ _)
  have back : (face M).symm x ∈ A := by simpa [x]
  have gi := gap c.arc.sub vx back hx (fun z a e => congrArg _ (i.last _ a e _ hb hx))
  rw [hex] at gi
  obtain ⟨lt,front,ha⟩ := gi
  let a := ((face M)^(6-A.card)) x
  let y := face M (M.flip a)
  have ha' : (face M).symm a ∉ A := by
    have g := front (5-A.card) (by omega)
    unfold a
    rw [show 6-A.card=5-A.card+1 by omega,pow_succ',mul_apply,Equiv.symm_apply_apply]
    exact g
  have vy : (face M).SameCycle M.root y := (orb.mp (c.arc.shared _ ha)).trans (step _ _)
  have by' : (face M).symm y ∈ A.image M.flip := by
    unfold y
    rw [Equiv.symm_apply_apply]
    exact mem_image_of_mem M.flip ha
  have sub : A.image M.flip ⊆ orbit (face M) M.root := by
    intro d e; obtain ⟨u,k,rfl⟩ := mem_image.mp e; exact c.arc.shared _ k
  have go := gap sub vy by' (fun u => ha' ((reverseBlock c ha).mp u)) (by
    intro d e m
    obtain ⟨u,k,rfl⟩ := mem_image.mp e
    have eq := i.first _ k (fun k' => m ((reverseBlock c k).mpr k')) _ ha ha'
    exact congrArg (fun z => face M (M.flip z)) eq)
  rw [card_image_of_injective _ M.flip.injective] at go
  refine ⟨x,y,lt,go.1,vx,back,?_,ha,rfl,?_⟩
  · intro j hj
    exact (c.keep _).mp (offArc c (sameCycle_pow_right.mpr vx) (front j hj))
  · intro j hj
    rintro (e|e)
    · exact c.inner (orb.mpr ((sameCycle_pow_right.mpr vy).trans (orb.mp (c.arc.sub e)).symm))
    · apply go.2.1 _ hj
      exact mem_image.mpr ⟨_,e,c.localData.inv _⟩

theorem preciseDelete (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    ∃ x y, Stretches M A f x y ∧ ∃ K : Keep M, Cut M K f A ∧ Rooted K f ∧
      Proper p K.small ∧ ∃ d ∈ outside K.small, K.old d=x ∧
      boundaryWord K.small d=replacement M A.card y ∧
      (Hit M → Hit K.small) ∧
      K.small.size + 2*A.card = M.size := by
  obtain ⟨K,c,r,j,_,_,q,_⟩ := deleteHex h a inner hex big i hs g
  obtain ⟨x,y,t⟩ := stretches c i hex
  obtain ⟨d,rfl⟩ := oldExists ((c.keep x).mpr (t.inner 0 (by have := t.short; omega)))
  have e := (outsideAfter c i r d).mpr (.inl t.here)
  exact ⟨_,_,t,K,c,r,j,d,e,rfl,(wordAfter c i r hex e).trans (readStrip t h c),
    fun k => hitAfter k c i r hex,q⟩

theorem officialWord {w : List ℕ} (h : IsPatch w M) (a : Arc M f A)
    (inner : f ∉ outside M) (hex : (orbit (face M) f).card=6)
    (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    ∃ x y, Stretches M A f x y ∧ ∃ K : Keep M, Cut M K f A ∧
      IsPatch (replacement M A.card y) K.small ∧
      K.small.size + 2*A.card = M.size := by
  obtain ⟨u,v⟩ := fromPatch h
  obtain ⟨x,y,t,K,c,_,j,d,e,_,l,r,q⟩ := preciseDelete u a inner hex big i hs g
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,_⟩ := toPatch j (r v)
  exact ⟨x,y,t,K,c,⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,d,e,.inl l⟩,q⟩
end Disk
end

section
/- Frame -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)} {k : ℕ}

/-- The one retained mark is in the smaller map. All names of
erased darts are local positions. They are not part of that mark. -/
structure Frame (M : MapData) (K : Keep M) (f : D M) (A : Finset (D M)) (k : ℕ) where
  cut : Cut M K f A
  line : Interval M A
  hex : (orbit (face M) f).card=6
  len : A.card=k
  mark : D K.small
  y : D M
  stretch : Stretches M A f (K.old mark) y

theorem framed (c : Cut M K f A) (i : Interval M A) (hex : (orbit (face M) f).card=6)
    (h : A.card=k) : Nonempty (Frame M K f A k) := by
  obtain ⟨x,y,t⟩ := stretches c i hex
  obtain ⟨d,rfl⟩ := oldExists ((c.keep x).mpr (t.inner 0 (by have := t.short; omega)))
  exact ⟨⟨c,i,hex,h,d,y,t⟩⟩

namespace Frame
variable (T : Frame M K f A k)
include T in
theorem positive : 0 < k := by
  obtain ⟨x,h,_⟩ := T.cut.arc.stop
  rw [←T.len]; exact card_pos.mpr ⟨x,h⟩

noncomputable def base := ((face M)^(6-A.card)) (K.old T.mark)
noncomputable def point (j : ℕ) := ((face M)^j) T.base
theorem first : T.base ∈ A := T.stretch.front
theorem pred : (face M).symm T.base ∉ A := by
  have e := T.stretch.short
  unfold base
  rw [show 6-A.card=5-A.card+1 by omega,pow_succ',mul_apply,Equiv.symm_apply_apply]
  exact fun g => T.stretch.inner _ (by omega : 5-A.card<6-A.card) (.inl g)

theorem run : (∀ j < k, T.point j ∈ A) ∧ T.point k = K.old T.mark := by
  let I := orbit (face M) f
  let S := I \ A
  have u : S ⊆ I := sdiff_subset
  have v := orb.mp (T.cut.arc.sub T.first)
  have g : (face M).symm T.base ∈ S :=
    mem_sdiff.mpr ⟨orb.mpr (sameCycle_symm_apply_right.mpr v),T.pred⟩
  have ng : T.base ∉ S := fun h => (mem_sdiff.mp h).2 T.first
  have w (y : D M) (a : y ∈ S) (b : face M y ∉ S) : face M y = T.base := by
    have t : face M y ∈ A := by
      by_contra e
      exact b (mem_sdiff.mpr ⟨orb.mpr ((orb.mp (u a)).trans (step _ _)),e⟩)
    apply T.line.first _ t _ _ T.first T.pred
    rw [Equiv.symm_apply_apply]; exact (mem_sdiff.mp a).2
  have z := gap u v g ng w
  have h : I.card-S.card=k := by
    have a : S.card+A.card=I.card := card_sdiff_add_card_eq_card T.cut.arc.sub
    rw [←T.len]; omega
  change S.card < I.card ∧ (∀ j < I.card-S.card, T.point j ∉ S) ∧ T.point (I.card-S.card) ∈ S at z
  rw [h] at z
  have ok (j : ℕ) (hj : j < k) : T.point j ∈ A := by
    by_contra n
    exact z.2.1 j hj (mem_sdiff.mpr ⟨orb.mpr (sameCycle_pow_right.mpr v),n⟩)
  refine ⟨ok,?_⟩
  have endA := (mem_sdiff.mp z.2.2).2
  have r : (face M).symm (T.point k) ∈ A := by
    have e : ((face M).symm (T.point k))=T.point (k-1) := by
      have h' : k-1+1=k := by have := T.positive; omega
      have a : face M (T.point (k-1))=T.point k := by
        unfold point; rw [←mul_apply,←pow_succ',h']
      exact (Equiv.symm_apply_eq _).mpr a.symm
    rw [e]; exact ok _ (by have := T.positive; omega)
  have eq := T.line.last _ r (by rwa [Equiv.apply_symm_apply]) _ T.stretch.back
    (by rw [Equiv.apply_symm_apply]; exact fun e => safe T.cut.toBare T.mark (.inl e))
  exact (face M).symm.injective eq

theorem distinct {i j : ℕ} (hi : i < k) (hj : j < k) (e : T.point i=T.point j) : i=j := by
  have aux {a b : ℕ} (v : T.point a=T.point b) (l : b < k) (g : a < b) : False := by
    have p := T.run.2
    have t : T.point k ∉ A := fun g => safe T.cut.toBare T.mark (.inl (p ▸ g))
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' l.le
    have eq : T.point k=T.point (m+a) := by
      unfold point at *
      rw [congrArg (fun j : ℕ => (face M)^j) hm,pow_add,pow_add,mul_apply,mul_apply,v]
    exact t (eq.symm ▸ T.run.1 _ (by omega))
  exact le_antisymm (le_of_not_gt (aux e.symm hi)) (le_of_not_gt (aux e hj))

theorem endMark : T.y = K.old (((face K.small)^(6-k)) T.mark) := by
  have h (j : ℕ) : K.old (((face K.small)^j) T.mark) =
      (advance M A)^[j] (K.old T.mark) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',mul_apply,advanceRule T.cut,ih,Function.iterate_succ_apply']
  rw [h]; exact (crossStep T.stretch).symm.trans (congrArg (fun j : ℕ => (advance M A)^[6-j] (K.old T.mark)) T.len)

abbrev Slots (K : Keep M) (k : ℕ) := D K.small ⊕ Fin k ⊕ Fin k
noncomputable def place : Slots K k → D M
  | .inl d => K.old d
  | .inr (.inl j) => T.point j.val
  | .inr (.inr j) => M.flip (T.point j.val)

theorem separated (i j : Fin k) : T.point i.val ≠ M.flip (T.point j.val) := by
  intro e
  have g := T.run.1 i.val i.isLt
  rw [e] at g
  exact separate T.cut.toBare g (by rw [T.cut.localData.inv]; exact T.run.1 j.val j.isLt) SameCycle.rfl

theorem differs (d : D K.small) (i : Fin k) :
    K.old d ≠ T.point i.val ∧ K.old d ≠ M.flip (T.point i.val) := by
  constructor
  · exact fun e => safe T.cut.toBare d (.inl (e.symm ▸ T.run.1 i.val i.isLt))
  · intro e; apply safe T.cut.toBare d; right
    rw [e,T.cut.localData.inv]; exact T.run.1 i.val i.isLt

noncomputable def coords : Slots K k ≃ D M := Equiv.ofBijective T.place (by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (d|i|i) (e|j|j) h
    · exact congrArg Sum.inl (K.inj h)
    · exact ((T.differs d j).1 h).elim
    · exact ((T.differs d j).2 h).elim
    · exact ((T.differs e i).1 h.symm).elim
    · have eq := Fin.ext (T.distinct i.isLt j.isLt h)
      rw [eq]
    · exact (T.separated i j h).elim
    · exact ((T.differs e i).2 h.symm).elim
    · exact (T.separated j i h.symm).elim
    · have eq := Fin.ext (T.distinct i.isLt j.isLt (M.flip.injective h))
      rw [eq]
  · simp only [Slots,D,Fintype.card_sum,Fintype.card_fin]
    have e := darts T.cut; rw [T.len,two_mul] at e; exact e)
end Frame
end Disk
end

section
/- Lift -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
namespace Frame
variable {M N : MapData} {K : Keep M} {L : Keep N}
  {f : D M} {g : D N} {A : Finset (D M)} {B : Finset (D N)} {k : ℕ}
variable (T : Frame M K f A k) (U : Frame N L g B k)
    (e : D K.small ≃ D L.small)

noncomputable def lift : D M ≃ D N :=
  T.coords.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans U.coords)

theorem old (d : D K.small) : T.lift U e (K.old d) = L.old (e d) := by
  change U.coords ((Equiv.sumCongr e (Equiv.refl _)) (T.coords.symm (T.coords (.inl d)))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem along {i : ℕ} (hi : i < k) : T.lift U e (T.point i) = U.point i := by
  change U.coords ((Equiv.sumCongr e (Equiv.refl _))
    (T.coords.symm (T.coords (.inr (.inl ⟨i,hi⟩))))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem back {i : ℕ} (hi : i < k) :
    T.lift U e (M.flip (T.point i)) = N.flip (U.point i) := by
  change U.coords ((Equiv.sumCongr e (Equiv.refl _))
    (T.coords.symm (T.coords (.inr (.inr ⟨i,hi⟩))))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem sideStep (i : ℕ) : face M (T.point i)=T.point (i+1) := by
  rw [point,point,pow_succ',mul_apply]
theorem reverseStep (i : ℕ) (hi : i+1 < k) :
    face M (M.flip (T.point (i+1))) = M.flip (T.point i) := by
  have z := T.cut.arc.shared _ (T.run.1 _ hi)
  have y := T.cut.arc.shared _ (T.run.1 i (by omega))
  apply T.cut.localData.faceSimple
  · exact ((orb.mp z).trans (step _ _)).symm.trans (orb.mp y)
  · rw [face,mul_apply,T.cut.localData.inv,←T.sideStep]
    exact ((tailFlip _).trans (step _ _)).symm

variable (ef : ∀ d, e (K.small.flip d)=L.small.flip (e d))
  (er : ∀ d, e (K.small.turn d)=L.small.turn (e d)) (em : e T.mark=U.mark)
include ef in
theorem liftFlip (d : D M) : T.lift U e (M.flip d)=N.flip (T.lift U e d) := by
  obtain ⟨(d|i|i),rfl⟩ := T.coords.surjective d
  · change T.lift U e (M.flip (K.old d)) = N.flip (T.lift U e (K.old d))
    rw [←K.flip,old,old,ef,L.flip]
  · change T.lift U e (M.flip (T.point i.val))=N.flip (T.lift U e (T.point i.val))
    rw [along T U e i.isLt,back T U e i.isLt]
  · change T.lift U e (M.flip (M.flip (T.point i.val)))=N.flip (T.lift U e (M.flip (T.point i.val)))
    rw [T.cut.localData.inv,back T U e i.isLt,U.cut.localData.inv,along T U e i.isLt]

include ef er em in
theorem liftY : T.lift U e T.y = U.y := by
  have h (j : ℕ) : e (((face K.small)^j) T.mark) = ((face L.small)^j) U.mark := by
    induction j with
    | zero => exact em
    | succ j ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,face,face,mul_apply,
        mul_apply,er,ef]; rw [face,face] at ih; rw [ih]
  rw [T.endMark,U.endMark,old,h]

include ef er em in
theorem offFace (d : D M) (hd : ¬ K.S d) :
    T.lift U e (face M d)=face N (T.lift U e d) := by
  obtain ⟨(x|i|i),rfl⟩ := T.coords.surjective d
  · exact (hd (K.e.symm x).property).elim
  · change T.lift U e (face M (T.point i.val))=face N (T.lift U e (T.point i.val))
    rw [along T U e i.isLt,sideStep,sideStep]
    by_cases h : i.val+1 < k
    · exact T.along U e h
    · have m : i.val+1=k := by omega
      rw [m,T.run.2,U.run.2,old,em]
  · change T.lift U e (face M (M.flip (T.point i.val)))=face N (T.lift U e (M.flip (T.point i.val)))
    rw [back T U e i.isLt]
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero =>
      change T.lift U e (face M (M.flip T.base))=face N (N.flip U.base)
      rw [show face M (M.flip T.base)=T.y from T.stretch.across,
          show face N (N.flip U.base)=U.y from U.stretch.across,liftY T U e ef er em]
    | succ j =>
      dsimp
      rw [T.reverseStep j hj,U.reverseStep j hj,back T U e (by omega : j < k)]

include ef er em in
theorem liftTurn (d : D M) : T.lift U e (M.turn d)=N.turn (T.lift U e d) := by
  let H := T.lift U e
  let r := H.symm.permCongr N.turn
  have comm (x : D M) : H (r x)=N.turn (H x) := by
    simp only [r,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  have pres (x : D M) : L.S (H x) ↔ K.S x := by
    constructor
    · intro h
      obtain ⟨u,hu⟩ := oldExists h
      have t : K.old (e.symm u)=x := by
        apply H.injective
        change T.lift U e (K.old (e.symm u)) = _
        rw [old,Equiv.apply_symm_apply]; exact hu
      rw [←t]; exact (K.e.symm _).property
    · intro h; obtain ⟨u,rfl⟩ := oldExists h
      unfold H; rw [old]; exact (L.e.symm _).property
  have cutEq : Trace.cut M.turn K.S=Trace.cut r K.S := by
    apply Equiv.ext; intro x; apply Subtype.ext
    apply H.injective
    rw [Trace.equivariant H comm pres]
    obtain ⟨u,rfl⟩ := K.e.symm.surjective x
    have t : (⟨H (K.e.symm u).val,(pres _).mpr (K.e.symm u).property⟩ : Subtype L.S) =
        L.e.symm (e u) := Subtype.ext (T.old U e u)
    rw [t]
    exact (congrArg (fun a : Subtype K.S => H a.val) (K.turn u).symm).trans
      ((T.old U e (K.small.turn u)).trans ((congrArg L.old (er u)).trans
        (congrArg Subtype.val (L.turn (e u)))))
  have off (x : D M) (a : ¬K.S x) : M.turn x=r x := by
    apply H.injective; rw [comm]
    have t := T.offFace U e ef er em (M.flip x) (fun h => a ((K.stable x).mp h))
    rw [liftFlip T U e ef,face,face,mul_apply,mul_apply,T.cut.localData.inv,
      U.cut.localData.inv] at t
    exact t
  have eq := Trace.unique_from_erased cutEq off
  exact (congrArg H (congrArg (fun s : Equiv.Perm (D M) => s d) eq)).trans (comm d)

include ef er em in
theorem liftIso : Isomorphic M N := by
  refine ⟨T.lift U e,T.liftFlip U e ef,.inl ⟨T.liftTurn U e ef er em,?_⟩⟩
  have h (x : D M) : T.lift U e (face M x) = face N (T.lift U e x) := by
    rw [face,face,mul_apply,mul_apply,liftTurn T U e ef er em,liftFlip T U e ef]
  have v := transport (T.lift U e) h (orb.mp (T.cut.arc.shared _ T.first))
  have t : T.lift U e (M.flip T.base)=N.flip U.base := T.back U e T.positive
  rw [t] at v
  exact v.trans (orb.mp (U.cut.arc.shared _ U.first)).symm
end Frame
end Disk
end

section
/- Walk -/
open OMA.S_oeis_a197988 Eight PowerSeries
namespace Peel
/- A reflection is allowed only if it was present at the initial site.
   The flag is never recomputed after a move. -/
def axis (n a : ℕ) := a=0 ∨ 2*a=n
def down (n a : ℕ) := if a=0 then n-3 else n-2
abbrev Site (n : ℕ) := {a : ℕ // 2*a ≤ n}
abbrev Stop (n : ℕ) (b : Prop) := {y : ℕ // y < n ∧ (b → 2*y ≤ n)}
abbrev Pair (n : ℕ) := {q : ℕ × ℕ // q.1 < q.2 ∧ q.2 < n ∧
    (if q.1=0 then 2*q.2 ≤ n else q.1+q.2 ≤ n)}
structure Path where
  h : ℕ
  t : ℕ
  m : ℕ
  r : ℕ
  y : ℕ
def Fits (n a : ℕ) (b : Prop) (p : Path) : Prop :=
  n=p.m+2*p.h+3*p.t ∧ a=p.h+p.r ∧ 2*p.r ≤ p.m ∧
  (0 < p.t → p.r=0) ∧ p.y < p.m ∧ (b → 2*p.y ≤ p.m)
abbrev All (n a : ℕ) (b : Prop) := {p : Path // Fits n a b p}
abbrev More (n a : ℕ) (b : Prop) := {p : Path // Fits n a b p ∧ 0 < p.h+p.t}
def push (a : ℕ) (p : Path) : Path :=
  if a=0 then {p with t := p.t+1} else {p with h := p.h+1}
def pop (a : ℕ) (p : Path) : Path :=
  if a=0 then {p with t := p.t-1} else {p with h := p.h-1}
variable {n a : ℕ} {b : Prop}
theorem push_ok {p : Path} (e : Fits (down n a) (a-1) b p) :
    Fits n a b (push a p) ∧ 0<(push a p).h+(push a p).t := by
  rcases p with ⟨h,t,m,r,y⟩
  simp only [Fits,down,push] at *
  split_ifs at * <;> grind
theorem pop_ok {p : Path} (e : Fits n a b p ∧ 0 < p.h+p.t) :
    Fits (down n a) (a-1) b (pop a p) ∧ push a (pop a p) = p := by
  rcases p with ⟨h,t,m,r,y⟩
  simp only [Fits,down,push,pop] at *
  split_ifs at * <;> grind
def move (n a : ℕ) (b : Prop) : More n a b ≃ All (down n a) (a-1) b where
  toFun p := ⟨pop a p.val, (pop_ok p.property).1⟩
  invFun p := ⟨push a p.val, push_ok p.property⟩
  left_inv p := Subtype.ext (pop_ok p.property).2
  right_inv p := by apply Subtype.ext; change pop a (push a p.val) = p.val
                    simp [pop,push]; split <;> rfl

def start (n a : ℕ) (b : Prop) (ha : 2*a ≤ n) : Stop n b ⊕ More n a b ≃ All n a b where
  toFun
    | .inl y => ⟨⟨0,0,n,a,y.val⟩,by simp [Fits,ha,y.property.1]; exact y.property.2⟩
    | .inr q => ⟨q.val,q.property.1⟩
  invFun p := if h : 0 < p.val.h+p.val.t then .inr ⟨p.val,p.property,h⟩
    else .inl ⟨p.val.y,by
      obtain ⟨⟨i,t,m,r,y⟩,e⟩ := p
      have ee : Fits n a b ⟨i,t,m,r,y⟩ := e
      simp only [Fits] at ee
      dsimp at h ⊢
      grind⟩
  left_inv := by
    rintro (y|q)
    · simp
    · simp [q.property.2]
  right_inv := by
    rintro ⟨⟨i,t,m,r,y⟩,e⟩
    dsimp
    by_cases h : 0 < i + t
    · rw [dif_pos h]
    · rw [dif_neg h]; apply Subtype.ext
      change Path.mk 0 0 n a y = Path.mk i t m r y
      unfold Fits at e
      grind

abbrev Parts (n : ℕ) := Stop n True ⊕ Pair n ⊕ (Σ i : Site n, More n i.val (axis n i.val))
def join {n : ℕ} : Parts n → Terminal n
  | .inl y => ⟨.triple n y.val,by have := y.property; simp only [Good,mass]; grind⟩
  | .inr (.inl x) => ⟨.pair n x.val.1 x.val.2,x.property,rfl⟩
  | .inr (.inr ⟨a,p⟩) => ⟨.sole p.val.h p.val.t p.val.m p.val.r p.val.y,by
      have := p.property
      simp only [Good,mass,Fits,axis] at *
      grind⟩
def unjoin {n : ℕ} : Terminal n → Parts n
  | ⟨.triple m y,e⟩ => .inl ⟨y,by simp only [mass,Good] at e; grind⟩
  | ⟨.pair m i j,e⟩ => .inr (.inl ⟨(i,j),by simp only [mass,Good] at e; dsimp; grind⟩)
  | ⟨.sole h t m r y,e⟩ => .inr (.inr ⟨⟨h+r,by simp only [mass,Good] at e; grind⟩,
      ⟨⟨h,t,m,r,y⟩,by have ee : Good (.sole h t m r y) ∧ mass (.sole h t m r y) = n := e
                      simp only [Good,mass] at ee
                      simp only [Fits,axis]; grind⟩⟩)
def finish (n : ℕ) : Parts n ≃ Terminal n where
  toFun := join
  invFun := unjoin
  right_inv := by
    rintro ⟨(⟨m,y⟩|⟨m,i,j⟩|⟨h,t,m,r,y⟩),e⟩
    all_goals change _ ∧ _ = n at e; obtain ⟨_,rfl⟩ := e; rfl
  left_inv := by
    rintro (y|x|⟨⟨a,ha⟩,⟨⟨h,t,m,r,y⟩,e⟩⟩)
    · rfl
    · rfl
    · have eq : a=h+r := e.1.2.1
      subst a
      rfl

end Peel
end

section
/- Mirror -/
namespace Peel
/- Isomorphisms left after rotations act by one reflection at most. -/
def folded {X Y : Type} (R : X → X → Prop) (f : X → Y) (g : Y → X)
    (h : ∀ x y, R x y → f x = f y) (l : ∀ x, g (f x) = x ∨ R x (g (f x)))
    (r : ∀ y, f (g y) = y) : Quot R ≃ Y where
  toFun := Quot.lift f h
  invFun y := Quot.mk R (g y)
  left_inv := by
    intro q; induction q using Quot.inductionOn with
    | _ x =>
      change Quot.mk R (g (f x)) = Quot.mk R x
      rcases l x with e|e
      · rw [e]
      · exact (Quot.sound e).symm
  right_inv := r

def flipY (n : ℕ) (b : Prop) (i j : Fin n) : Prop :=
  b ∧ ((i.val=0 ∧ j.val=0) ∨ (i.val+j.val=n))
abbrev Ring (n : ℕ) (b : Prop) := Quot (flipY n b)
noncomputable def chooseY (n : ℕ) (b : Prop) (i : Fin n) : Stop n b := by
  classical
  exact ⟨if b ∧ n<2*i.val then n-i.val else i.val,by have := i.isLt; split <;> grind⟩
def forgetY (n : ℕ) (b : Prop) (i : Stop n b) : Fin n := ⟨i.val,i.property.1⟩
noncomputable def mirrorY (n : ℕ) (b : Prop) : Ring n b ≃ Stop n b := by
  apply folded (flipY n b) (chooseY n b) (forgetY n b)
  · intro x y h; apply Subtype.ext
    have := x.isLt; have := y.isLt
    simp only [chooseY]; unfold flipY at h; split_ifs <;> grind
  · intro x
    have := x.isLt
    simp only [Fin.ext_iff,flipY,forgetY,chooseY]; split <;> grind
  · intro y; apply Subtype.ext
    have h := y.property.2
    simp only [chooseY,forgetY]; grind

abbrev Ordered (n : ℕ) := {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 < n}
def swap (n : ℕ) (p : ℕ × ℕ) :=
  if p.1=0 then (0,n-p.2) else (n-p.2,n-p.1)
def flipPair (n : ℕ) (p q : Ordered n) : Prop := swap n p.val = q.val
abbrev Double (n : ℕ) := Quot (flipPair n)
def ok (n : ℕ) (p : ℕ × ℕ) := if p.1=0 then 2*p.2 ≤ n else p.1+p.2 ≤ n
noncomputable def choosePair (n : ℕ) (p : Ordered n) : Pair n := by
  classical
  exact ⟨if ok n p.val then p.val else swap n p.val,by
      have h:=p.property
      simp only [ok,swap]; grind⟩
def forgetPair (n : ℕ) (p : Pair n) : Ordered n :=
  ⟨p.val,p.property.1,p.property.2.1⟩
noncomputable def mirrorPair (n : ℕ) : Double n ≃ Pair n := by
  apply folded (flipPair n) (choosePair n) (forgetPair n)
  · rintro ⟨⟨i,j⟩,h⟩ ⟨⟨k,l⟩,g⟩ e
    apply Subtype.ext
    simp only [choosePair,flipPair,swap,ok] at *
    split_ifs at * <;> grind
  · intro x
    simp only [Subtype.ext_iff,forgetPair,flipPair,choosePair]; grind
  · intro y; apply Subtype.ext
    have h := y.property.2.2
    simp only [choosePair,forgetPair,ok]; grind
end Peel
end

section
/- Shell -/
open OMA.S_oeis_a197988 Eight PowerSeries
namespace Peel
noncomputable section
abbrev Quad := ℕ → ℕ → ℕ → ℕ → Prop → Type
def full (Q : Quad) (n a : ℕ) (b : Prop) := Q (n-a) a n n b
def outer (Q : Quad) (n a : ℕ) (b : Prop) :=
  if a=0 then Q (n-1) 0 (n-1) (n+1) b else Q (n-a-1) (a-1) n n b
def allowed (n a : ℕ) (b : Prop) := 2*a ≤ n ∧ (b → axis n a)

/- Q counts four-sided disks with fixed boundary labels. b requests the
   reflection quotient about the specified axis. At an intermediate
   (x,1,x,s) the axis fixes sides 2 and 4, just as for (x,0,x,s).
   When two descriptions overlap the intended reflection must be specified:
   the equal-quadruple case is used only as a midpoint (or without reflection). -/
structure Rows (Q : Quad) where
  zeros : ∀ m s b, IsEmpty (Q 0 0 m s b)
  -- At a short corner, two one-side moves give (1,0,0,s-1).
  tiny : ∀ s b, 1 < s → IsEmpty (Q 1 0 1 s b)
  -- Remove two positive sides, or in the zero case two individual rows.
  parallel : ∀ u v s b, 0 < u → v ≤ u → u+v < s → (b → u=v) →
    Q u v s s b ≃ Q u v (s-1) (s-1) b
  -- Remove the fixed middle hexagon, then the three-side row.
  center : ∀ t s b, 2 ≤ t → t < s →
    Q t 0 t s b ≃ Q (t-1) 1 (t-1) s b
  arms : ∀ t s b, 2 ≤ t → t < s →
    Q (t-1) 1 (t-1) s b ≃ Q (t-1) 0 (t-1) (s-2) b

/- After promotion at one chosen rim pentagon, split on the presence
   of another. On the sole-hit side remove only the opposite row(s).
   No iterated reduction, termination, or terminal classification assumed. -/
structure Chart (Q : Quad) where
  rooted : ∀ n a b, 0 < n → allowed n a b →
    full Q n a b ≃ Ring n b ⊕ outer Q n a b
  plain : ∀ n, 0 < n → Classes (boundary n) ≃
    Ring n True ⊕ Double n ⊕ (Σ i : Site n, outer Q n i.val (axis n i.val))

variable {Q : Quad}
def nilIso (A B : Type) (ha : IsEmpty A) (hb : IsEmpty B) : A ≃ B where
  toFun a := (ha.false a).elim
  invFun b := (hb.false b).elim
  left_inv a := (ha.false a).elim
  right_inv b := (hb.false b).elim

def corner (L : Rows Q) (t s : ℕ) (b : Prop) (ht : 2 ≤ t) (hs : t < s) :
    Q t 0 t s b ≃ Q (t-1) 0 (t-1) (s-2) b :=
  (L.center t s b ht hs).trans (L.arms t s b ht hs)

def shrink (L : Rows Q) (n a : ℕ) (b : Prop) (hn : 0 < n) (ha : allowed n a b) :
    outer Q n a b ≃ full Q (down n a) (a-1) b := by
  unfold outer full down
  by_cases h : a=0
  · subst a; simp only [if_true,Nat.zero_sub,Nat.sub_zero]
    by_cases h4 : 4 ≤ n
    · have e := (corner L (n-1) (n+1) b (by omega) (by omega)).trans
        (corner L (n-1-1) (n+1-2) b (by omega) (by omega))
      rw [show n-1-1-1=n-3 by omega,show n+1-2-2=n-3 by omega] at e
      exact e
    · rw [show n-3=0 by omega]
      apply nilIso _ _ _ (L.zeros 0 0 b)
      by_cases h1 : n=1
      · subst n; exact L.zeros 0 2 b
      by_cases h2 : n=2
      · subst n; exact L.tiny 3 b (by decide)
      have e : n=3 := by omega
      subst n
      exact ⟨fun x => (L.tiny 2 b (by decide)).false
        (corner L 2 4 b (by decide) (by decide) x)⟩
  · simp only [if_neg h]
    obtain ⟨ha,hb⟩ := ha
    by_cases h2 : n≤2
    · have e : n=2 := by omega
      have f : a=1 := by omega
      subst a; subst n
      exact nilIso _ _ (L.zeros 2 2 b) (L.zeros 0 0 b)
    have p : b → n-a-1=a-1 := by unfold axis at hb; grind
    rw [show n-2-(a-1)=n-a-1 by omega]
    exact (L.parallel (n-a-1) (a-1) n b (by omega) (by omega) (by omega) p).trans
      (L.parallel (n-a-1) (a-1) (n-1) b (by omega) (by omega) (by omega) p)

theorem smaller {n a : ℕ} {b : Prop} (h : allowed n a b) :
    allowed (down n a) (a-1) b := by
  simp only [allowed,down,axis] at *
  split <;> grind
theorem less {n a : ℕ} (h : 0 < n) : down n a < n := by unfold down; split <;> omega

theorem allPaths (L : Rows Q) (C : Chart Q) (n : ℕ) :
    ∀ a b, allowed n a b → Nonempty (full Q n a b ≃ All n a b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha
    by_cases hn : n=0
    · subst n
      have h : a=0 := by have := ha.1; omega
      subst a
      refine ⟨nilIso _ _ (L.zeros 0 0 b) ⟨?_⟩⟩
      intro p
      have := p.property
      unfold Fits at this
      omega
    have hp : 0 < n := by omega
    obtain ⟨e⟩ := ih (down n a) (less hp) (a-1) b (smaller ha)
    exact ⟨(C.rooted n a b hp ha).trans ((Equiv.sumCongr (mirrorY n b)
      (((shrink L n a b hp ha).trans e).trans (move n a b).symm)).trans (start n a b ha.1))⟩

def onePath (L : Rows Q) (C : Chart Q) (n : ℕ) (h : 0 < n) (i : Site n) :
    outer Q n i.val (axis n i.val) ≃ More n i.val (axis n i.val) := by
  have ha : allowed n i.val (axis n i.val) := ⟨i.property,id⟩
  exact ((shrink L n i.val _ h ha).trans
    (allPaths L C _ _ _ (smaller ha)).some).trans (move _ _ _).symm

def classify (L : Rows Q) (C : Chart Q) (n : ℕ) (h : 0 < n) :
    Classes (boundary n) ≃ Terminal n :=
  (C.plain n h).trans ((Equiv.sumCongr (mirrorY n True)
    (Equiv.sumCongr (mirrorPair n) (Equiv.sigmaCongrRight (onePath L C n h)))).trans (finish n))

theorem reduction (L : Rows Q) (C : Chart Q) :
    (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X :=
  terminal_reduction fun n h => ⟨classify L C n h⟩
end
end Peel
end

section
/- Lossless -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm
namespace Disk

/-- The smaller object retains exactly one boundary dart as a mark.
Its isomorphisms preserve the cyclic order. -/
def SameMarked (M N : MapData) (x : D M) (y : D N) :=
  ∃ e : D M ≃ D N, (∀ d, e (M.flip d)=N.flip (e d)) ∧
    (∀ d, e (M.turn d)=N.turn (e d)) ∧ e x=y

/-- A deletion with its precise boundary replacement. -/
structure Output (M : MapData) (f : D M) (A : Finset (D M)) (p k : ℕ) where
  K : Keep M
  frame : Frame M K f A k
  proper : Proper p K.small
  marked : frame.mark ∈ outside K.small
  word : boundaryWord K.small frame.mark = replacement M k frame.y
  size : K.small.size + 2*k=M.size
  rim : Hit M → Hit K.small

variable {M N : MapData} {f : D M} {g : D N} {A : Finset (D M)} {B : Finset (D N)}
  {p q k : ℕ}
theorem Output.reflectIso (X : Output M f A p k) (Y : Output N g B q k)
    (e : SameMarked X.K.small Y.K.small X.frame.mark Y.frame.mark) :
    Isomorphic M N := by
  obtain ⟨e,h₁,h₂,h₃⟩ := e
  exact X.frame.liftIso Y.frame e h₁ h₂ h₃

theorem Output.patch (X : Output M f A 3 k) (r : Hit M) :
    IsPatch (replacement M k X.frame.y) X.K.small := by
  obtain ⟨a,b,c,d,e,f',g,h,i,j,l,m,_⟩ := toPatch X.proper (X.rim r)
  exact ⟨a,b,c,d,e,f',g,h,i,j,l,m,X.frame.mark,X.marked,.inl X.word⟩

theorem lossless (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    Nonempty (Output M f A p A.card) := by
  obtain ⟨K,c,r⟩ := construct h a inner hex big hs g
  obtain ⟨T⟩ := framed c i hex rfl
  have m := (outsideAfter c i r T.mark).mpr (.inl T.stretch.here)
  exact ⟨⟨K,T,properAfter h c i r hex,m,
     (wordAfter c i r hex m).trans (readStrip T.stretch h c),darts c,
     fun k => hitAfter k c i r hex⟩⟩

/-- The official predicate at input and output, with uniqueness up to
official isomorphism for each fixed ordered marked output and cut length.
This does not assert surjectivity onto all patches of the smaller word. -/
theorem oneHexagon {w : List ℕ} (h : IsPatch w M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (guard : Guard M s) :
    ∃ X : Output M f A 3 A.card, IsPatch (replacement M A.card X.frame.y) X.K.small ∧
    ∀ (N : MapData) (g : D N) (B : Finset (D N)) (Y : Output N g B 3 A.card),
      SameMarked X.K.small Y.K.small X.frame.mark Y.frame.mark → Isomorphic M N := by
  obtain ⟨p,r⟩ := fromPatch h
  obtain ⟨X⟩ := lossless p a inner hex big i hs guard
  exact ⟨X,X.patch r,fun _ _ _ Y => X.reflectIso Y⟩
end Disk
end

section
/- Exact -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {w : List ℕ}
/-- The erased set exhausts the shared edges on the chosen face. -/
def ExactContact (M : MapData) (f : D M) (A : Finset (D M)) :=
  ∀ x ∈ orbit (face M) f, Shared M x → x ∈ A

theorem cleanOfExact (b : Bare M K f A) (e : ExactContact M f A) : Cut M K f A := by
  refine ⟨b,?_⟩
  intro x hx h
  have u : x ∉ outside M := fun t => b.inner (orb.mpr ((orb.mp t).trans (orb.mp hx).symm))
  rw [vert]
  rcases b.localData.touch u h with g|g
  · exact .inl (e _ hx g)
  · exact .inr (e _ (orb.mpr (sameCycle_symm_apply_right.mpr (orb.mp hx))) g)

/- A surviving extra contact puts both directions of an edge on the
same merged face. This is impossible at a nontrivial vertex on a simple face. -/
theorem necessary (b : Bare M K f A) (i : Interval M A)
    (j : Local K.small) : ExactContact M f A := by
  intro x hx t
  by_contra h
  have e : K.S x := by
    apply (b.keep _).mpr
    rintro (u|u)
    · exact h u
    · exact b.inner (orb.mpr ((fromOut b u).trans (orb.mp hx).symm))
  obtain ⟨d,rfl⟩ := oldExists e
  have v : zone M f (K.old (K.small.flip d)) := by
    rw [K.flip]; exact .inr (orb.mp t)
  have g := (merged b i v (.inl (orb.mp hx))).symm.trans (step _ _)
  rw [face,mul_apply,j.inv] at g
  exact j.move d (j.faceSimple _ _ g (step _ _)).symm

theorem exactCriterion (h : Proper p M) (b : Bare M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) :
    Proper p K.small ↔ ExactContact M f A :=
  ⟨fun v => necessary b i v.basic,fun e => properAfter h (cleanOfExact b e) i r hex⟩

theorem chooseBare (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M) :
    ∃ K : Keep M, Bare M K f A ∧ Rooted K f := by
  obtain ⟨x,hx,k⟩ := a.stop
  have z := (orb.mp (a.sub hx)).trans (step _ _)
  have u : ¬ ErasedDart M A (face M x) := by
    rintro (l|l)
    · exact k l
    · have t := a.shared _ l
      unfold Shared at t; rw [h.basic.inv] at t
      exact inner (orb.mpr ((orb.mp t).trans z.symm))
  let K := number M (fun d => ¬ ErasedDart M A d) (flip_closed h.basic A) ⟨face M x,u⟩
  refine ⟨K,⟨h.basic,a,inner,fun _ => Iff.rfl⟩,?_⟩
  unfold Rooted; rw [K.old_root]; exact .inl z

theorem exactPatch (h : IsPatch w M) (b : Bare M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) :
    (∃ u, IsPatch u K.small) ↔ ExactContact M f A := by
  constructor
  · rintro ⟨u,v⟩
    exact necessary b i (local_of_patch v)
  · intro e
    obtain ⟨p,t⟩ := fromPatch h
    have c := cleanOfExact b e
    exact ⟨_,toPatch (properAfter p c i r hex) (hitAfter t c i r hex)⟩

/-- No guard, lower bound on length, selected root or hypothesis
about the resulting disk. Both directions use actual dart definitions. -/
theorem exactLossless (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (i : Interval M A) :
    Nonempty (Output M f A p A.card) ↔ ExactContact M f A := by
  constructor
  · rintro ⟨X⟩
    exact necessary X.frame.cut.toBare i X.proper.basic
  · intro e
    obtain ⟨K,b,r⟩ := chooseBare h a inner
    have c := cleanOfExact b e
    obtain ⟨T⟩ := framed c i hex rfl
    have m := (outsideAfter c i r T.mark).mpr (.inl T.stretch.here)
    exact ⟨⟨K,T,properAfter h c i r hex,m,
      (wordAfter c i r hex m).trans (readStrip T.stretch h c),darts c,
      fun v => hitAfter v c i r hex⟩⟩
end Disk
end

section
/- Sharp -/
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f b : D M} {A : Finset (D M)}
variable {p : ℕ} {w : List ℕ}

/-- For a three-edge interval b is its last inner-face dart.
Only the middle edge of the complementary path needs inspection. -/
theorem middle (a : Arc M f A) (i : Interval M A) (hex : (orbit (face M) f).card=6)
    (hb : b ∈ A) (stop : face M b ∉ A) (k : A.card=3) :
    face M (face M b) ∉ vertices M A ∧
    face M (face M (face M b)) ∉ vertices M A := by
  have v := (orb.mp (a.sub hb)).trans (step _ _)
  have t := gap a.sub v (by simpa using hb) stop
    (fun z a' h => congrArg _ (i.last _ a' h _ hb stop))
  rw [hex,k] at t
  have h₁ : face M (face M b) ∉ A := by simpa using t.2.1 1 (by decide)
  have h₂ : face M (face M (face M b)) ∉ A := by
    simpa only [pow_two,mul_apply] using t.2.1 2 (by decide)
  rw [vert,vert,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ⟨not_or.mpr ⟨h₁,stop⟩,not_or.mpr ⟨h₂,h₁⟩⟩

theorem oneEdge (h : Local M) (a : Arc M f A) (i : Interval M A)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card)
    (hb : b ∈ A) (stop : face M b ∉ A) :
    ExactContact M f A ↔ (A.card=3 → ¬ Shared M (face M (face M b))) := by
  have t := ((orb.mp (a.sub hb)).trans (step _ _)).trans (step _ _)
  constructor
  · intro g k u
    exact (middle a i hex hb stop k).1 ((vert _).mpr (.inl (g _ (orb.mpr t) u)))
  intro g x hx s
  by_contra l
  obtain ⟨k,_,e,_⟩ := a.exceptional h big hex.le hx s l
  obtain ⟨p,q⟩ := middle a i hex hb stop k
  have m := mem_sdiff.mpr ⟨orb.mpr t,p⟩
  have n := mem_sdiff.mpr ⟨orb.mpr (t.trans (step _ _)),q⟩
  rw [e,mem_insert,mem_singleton] at m n
  rcases m with u|u
  · exact g k (u.symm ▸ s)
  rw [u] at n
  exact n.elim (h.two_ne x) (h.next_ne _)

/-- The complete dichotomy at lengths three through five. -/
theorem sharp (h : Proper p M) (a : Arc M f A) (i : Interval M A)
    (inner : f ∉ outside M) (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card)
    (hb : b ∈ A) (stop : face M b ∉ A) :
    Nonempty (Output M f A p A.card) ↔
    (A.card=3 → ¬ Shared M (face M (face M b))) :=
  (exactLossless h a inner hex i).trans (oneEdge h.basic a i hex big hb stop)

theorem officialSharp (h : IsPatch w M) (u : Bare M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card)
    (hb : b ∈ A) (stop : face M b ∉ A) :
    (∃ z, IsPatch z K.small) ↔
    (A.card=3 → M.flip (face M (face M b)) ∉ outside M) :=
  (exactPatch h u i r hex).trans (oneEdge u.localData u.arc i hex big hb stop)
end Disk
end

/- A197988, continuation, 2026-12-18. AI-assisted with OpenAI Codex.
See AddHex.markedPeel and AddHex.inverseRow.
The global classification for the official theorem remains open here. -/

section
/- Grow -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm
namespace AddHex
variable {M : MapData} {k : ℕ}
/-- Marked proper subarc of the exterior. No assumption about a larger map. -/
structure Site (M : MapData) (k : ℕ) where
  lo : 3 ≤ k
  hi : k ≤ 5
  x : D M
  rim : x ∈ outside M
  short : 6-k < (outside M).card
  ends : degree M x = 2 ∧ degree M (((face M)^(6-k)) x) = 2
  mid : ∀ j : ℕ, 0 < j → j < 6-k → degree M (((face M)^j) x) = 3
  fresh : ∀ i j : ℕ, i ≤ 6-k → j ≤ 6-k → ((face M)^i) x = ((face M)^j) x → i=j
namespace Site
variable (s : Site M k)
def y := ((face M)^(6-k)) s.x
theorem ne : s.x ≠ s.y := fun h => by
  have e := s.fresh 0 (6-k) (by omega) le_rfl h
  have := s.hi; omega

abbrev Flags (M : MapData) (k : ℕ) := D M ⊕ Fin k ⊕ Fin k
def o (d : D M) : Flags M k := .inl d
def a (i : Fin k) : Flags M k := .inr (.inl i)
def b (i : Fin k) : Flags M k := .inr (.inr i)
def J (M : MapData) (k : ℕ) : Flags M k → Flags M k
  | .inl d => o (M.flip d)
  | .inr (.inl i) => b i
  | .inr (.inr i) => a i
def first (s : Site M k) : Fin k := ⟨0,by have := s.lo; omega⟩
def last (s : Site M k) : Fin k := ⟨k-1,by have := s.lo; omega⟩
def enter (u : D M) : Flags M k :=
  if u=s.x then b s.last else if u=s.y then a s.first else o u
def R : Flags M k → Flags M k
  | .inl d => s.enter (M.turn d)
  | .inr (.inl i) => if h : i.val=0 then o s.y else b ⟨i.val-1,by omega⟩
  | .inr (.inr i) => if h : i.val+1 < k then a ⟨i.val+1,h⟩ else o s.x

theorem onto : Function.Surjective s.R := by
  rintro (d|i|i)
  · by_cases hx : d=s.x
    · subst d; exact ⟨b s.last,by simp [R,b,last,o]; intro h; omega⟩
    by_cases hy : d=s.y
    · subst d; exact ⟨a s.first,by simp [R,a,first,o]⟩
    exact ⟨o (M.turn.symm d),by simp [R,o,enter,hx,hy]⟩
  · by_cases h : i.val=0
    · have t : i=s.first := Fin.ext h
      subst i; exact ⟨o (M.turn.symm s.y),by simp [o,R,enter,s.ne.symm,a]⟩
    refine ⟨b ⟨i.val-1,by omega⟩,?_⟩
    simp [b,R,a]
    rw [dif_pos (by omega)]; congr; omega
  · by_cases h : i.val+1 < k
    · refine ⟨a ⟨i.val+1,h⟩,?_⟩
      simp [a,b,R]
    have t : i=s.last := Fin.ext (by simp [last];omega)
    subst i; exact ⟨o (M.turn.symm s.x),by simp [o,R,enter,b]⟩

noncomputable def rot : Equiv.Perm (Flags M k) :=
  Equiv.ofBijective s.R ⟨Finite.injective_iff_surjective.mpr s.onto,s.onto⟩
noncomputable def name (M : MapData) (k : ℕ) := Fintype.equivFin (Flags M k)
noncomputable def big : MapData where
  size := Fintype.card (Flags M k)
  flip := (name M k).permCongr (Equiv.Perm.sumCongr M.flip (Equiv.sumComm _ _))
  turn := (name M k).permCongr s.rot
  root := name M k (b s.last)
noncomputable def put : Flags M k ≃ D s.big := name M k
theorem turn (d : Flags M k) : s.big.turn (s.put d)=s.put (s.R d) := by
  change name M k (s.rot ((name M k).symm (name M k d))) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem flip (d : Flags M k) : s.big.flip (s.put d)=s.put (J M k d) := by
  change name M k ((Equiv.Perm.sumCongr M.flip (Equiv.sumComm _ _)) ((name M k).symm (name M k d))) = _
  rw [Equiv.symm_apply_apply]
  rcases d with d|i|i <;> rfl
theorem faceStep (d : Flags M k) : face s.big (s.put d)=s.put (s.R (J M k d)) := by
  rw [face,mul_apply,flip,turn]
end Site
end AddHex
end

section
/- Back -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
def saved (x : D s.big) := ∃ u, s.put (o u)=x
theorem saved_iff (x : Flags M k) : s.saved (s.put x) ↔ ∃ u : D M, (o u : Flags M k)=x := by
  simp [saved]
theorem keepFlip (x : D s.big) : s.saved (s.big.flip x) ↔ s.saved x := by
  obtain ⟨(d|i|i),rfl⟩ := s.put.surjective x <;> simp [flip,saved_iff,J,o,a,b]
noncomputable def emb : D M ≃ Subtype s.saved := Equiv.ofBijective
  (fun u => ⟨s.put (o u),u,rfl⟩) (by
    constructor
    · intro x y h; exact Sum.inl.inj (s.put.injective (congrArg Subtype.val h))
    · rintro ⟨x,u,rfl⟩; exact ⟨u,rfl⟩)
noncomputable def keep : Keep s.big where
  S := s.saved
  stable := s.keepFlip
  n := M.size
  e := s.emb.symm
  root := s.emb M.root
theorem skip (u : D M) :
    Trace.Jump s.big.turn s.saved (s.put (o u)) (s.put (o (M.turn u))) := by
  by_cases x : M.turn u=s.x
  · have g : s.big.turn (s.put (o u))=s.put (b s.last) := by
      rw [turn]; simp [o,R,enter,x]
    have t : s.big.turn (s.big.turn (s.put (o u))) = s.put (o (M.turn u)) := by
      rw [g,turn]; simp [R,b,last,x]; intro h; omega
    refine .skip (by rw [g,saved_iff];simp [b,o]) ?_
    rw [←t]; exact .hit (by rw [t]; exact ⟨_,rfl⟩)
  by_cases y : M.turn u=s.y
  · have g : s.big.turn (s.put (o u))=s.put (a s.first) := by
      rw [turn]; simp [o,R,enter,y,s.ne.symm]
    have t : s.big.turn (s.big.turn (s.put (o u))) = s.put (o (M.turn u)) := by
      rw [g,turn]; simp [R,a,first,y]
    refine .skip (by rw [g,saved_iff];simp [a,o]) ?_
    rw [←t]; exact .hit (by rw [t]; exact ⟨_,rfl⟩)
  have g : s.big.turn (s.put (o u))=s.put (o (M.turn u)) := by
    rw [turn]; simp [R,o,enter,x,y]
  rw [←g]; exact .hit (by rw [g]; exact ⟨_,rfl⟩)

theorem backTurn : s.keep.small.turn = M.turn := by
  ext u : 1
  apply s.put.injective.comp (show Function.Injective (o (k:=k) (M:=M)) from Sum.inl_injective)
  change s.keep.old (s.keep.small.turn u) = _
  unfold Keep.old
  rw [Keep.turn]
  exact (Trace.cut_spec _ _ _).unique (s.skip u)

theorem backFlip : s.keep.small.flip=M.flip := by
  apply Equiv.ext; intro u
  apply Sum.inl.inj (β:=Fin k ⊕ Fin k)
  apply s.put.injective
  change s.keep.old (s.keep.small.flip u) = s.put (o (M.flip u))
  rw [Keep.flip]
  exact s.flip (o u)
theorem recovery : s.keep.small=M := by
  have r : s.keep.small.root=M.root := s.emb.symm_apply_apply _
  change MapData.mk M.size s.keep.small.flip s.keep.small.turn s.keep.small.root = M
  rw [s.backFlip,s.backTurn,r]

end AddHex.Site
end

section
/- Vertex -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

abbrev Key (M : MapData) := Finset (D M) ⊕ ℕ
def vk (d : D M) : Key M := .inl (orbit M.turn d)
def path (j : ℕ) : Key M :=
  if j=0 then vk s.y else if j=k then vk s.x else .inr j
def vertex : Flags M k → Key M
  | .inl u => vk u
  | .inr (.inl i) => s.path i.val
  | .inr (.inr i) => s.path (i.val+1)
theorem path_inj (h : Proper p M) {i j : ℕ} (_hi : i ≤ k) (_hj : j ≤ k)
    (e : s.path i=s.path j) : i=j := by
  have hx := orb.mp s.rim
  have hy : (face M).SameCycle M.root s.y := sameCycle_pow_right.mpr hx
  have ne : orbit M.turn s.x ≠ orbit M.turn s.y :=
    fun t => s.ne (h.basic.faceSimple _ _ (hx.symm.trans hy) (eqOrb.mp t))
  unfold path vk at e
  split_ifs at e <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq]; grind

theorem vstep (d : Flags M k) : s.vertex (s.R d) = s.vertex d := by
  have l := s.lo
  rcases d with u|i|i
  · have e := sameOrb (step M.turn u)
    simp only [R,enter]
    split_ifs <;> simp only [a,b,o,first,last,vertex,path,vk] <;> grind
  · simp only [R]; split
    · rename_i h; simp [o,vertex,path,h]
    · rename_i h; simp [b,vertex,show i.val-1+1=i.val by omega]
  · simp only [R]; split
    · rfl
    · rename_i h; simp [o,vertex,path,show i.val+1=k by omega,show k≠0 by omega]

theorem veq {u v : Flags M k} (e : s.big.turn.SameCycle (s.put u) (s.put v)) :
    s.vertex u=s.vertex v := by
  obtain ⟨j,t⟩ := e.exists_nat_pow_eq
  suffices ∀ n : ℕ, ∀ w, ((s.big.turn)^n) (s.put u)=s.put w → s.vertex u=s.vertex w from this j v t
  intro n
  induction n with
  | zero => exact fun w g => congrArg s.vertex (s.put.injective g)
  | succ n ih =>
    intro w g
    obtain ⟨q,hq⟩ := s.put.surjective (((s.big.turn)^n) (s.put u))
    rw [pow_succ',mul_apply,←hq,turn] at g
    rw [←s.put.injective g,s.vstep]; exact ih q hq.symm

theorem inv (h : Proper p M) (d : D s.big) : s.big.flip (s.big.flip d)=d := by
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d <;> simp [flip,J,a,b,o,h.basic.inv]

theorem loopless (h : Proper p M) (d : D s.big) : ¬ s.big.turn.SameCycle d (s.big.flip d) := by
  obtain ⟨u,rfl⟩ := s.put.surjective d
  rw [flip]; intro t
  have v := s.veq t
  rcases u with x|i|i
  · exact h.basic.loop x (eqOrb.mp (Sum.inl.inj v))
  · have := s.path_inj h (i.isLt.le) i.isLt v; omega
  · have := s.path_inj h i.isLt i.isLt.le v; omega

theorem simple (h : Proper p M) (u v : D s.big) (g : s.big.turn.SameCycle u v)
    (r : s.big.turn.SameCycle (s.big.flip u) (s.big.flip v)) : u=v := by
  obtain ⟨d,rfl⟩ := s.put.surjective u
  obtain ⟨e,rfl⟩ := s.put.surjective v
  rw [flip,flip] at r
  have z := s.veq g; have w := s.veq r
  have l := s.lo
  have mixed (x y : D M) (i : Fin k) (u : vk x = s.path i.val)
      (v : vk y=s.path (i.val+1)) : False := by
    unfold vk path at *
    split_ifs at * <;> grind
  apply congrArg s.put
  rcases d with x|i|i <;> rcases e with y|j|j
  · exact congrArg Sum.inl (h.basic.simple x y (eqOrb.mp (Sum.inl.inj z)) (eqOrb.mp (Sum.inl.inj w)))
  · exact (mixed x _ j z w).elim
  · exact (mixed _ x j w z).elim
  · exact (mixed y _ i z.symm w.symm).elim
  · rw [Fin.ext (s.path_inj h i.isLt.le j.isLt.le z)]
  · have := s.path_inj h i.isLt.le j.isLt z
    have := s.path_inj h i.isLt j.isLt.le w; omega
  · exact (mixed _ y i w.symm z.symm).elim
  · have := s.path_inj h i.isLt j.isLt.le z
    have := s.path_inj h i.isLt.le j.isLt w; omega
  · rw [Fin.ext (s.path_inj h i.isLt.le j.isLt.le w)]

end AddHex.Site
end

section
/- Colour -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

def part (d : D M) := ∃ j : ℕ, j<6-k ∧ ((face M)^j) s.x=d
theorem partX : s.part s.x := ⟨0,by have := s.hi;omega,rfl⟩
theorem partY : ¬ s.part s.y := by
  rintro ⟨j,h,e⟩
  exact h.ne (s.fresh _ _ h.le le_rfl e)
theorem partNext (d : D M) :
    s.part d ↔ face M d=s.y ∨ (face M d≠s.x ∧ s.part (face M d)) := by
  constructor
  · rintro ⟨j,h,rfl⟩
    have e : face M (((face M)^j) s.x)=((face M)^(j+1)) s.x := by rw [pow_succ',mul_apply]
    rw [e]
    by_cases a : j+1=6-k
    · left; rw [a];rfl
    right; exact ⟨fun t => by have := s.fresh (j+1) 0 h (by omega) t;omega,
      j+1,by omega,rfl⟩
  · rintro (e|⟨n,j,h,e⟩)
    · have t := s.hi
      refine ⟨5-k,by omega,(face M).injective ?_⟩
      rw [e,y,show 6-k=5-k+1 by omega,pow_succ',mul_apply]
    cases j with
    | zero => exact (n e.symm).elim
    | succ j =>
      rw [pow_succ',mul_apply] at e
      exact ⟨j,by omega,(face M).injective e⟩

def tag : Flags M k → Finset (D M) × Prop
  | .inl d => (orbit (face M) d,s.part d)
  | .inr (.inl _) => (outside M,True)
  | .inr (.inr _) => (outside M,False)
theorem tagY : orbit (face M) s.y=outside M :=
  (sameOrb (sameCycle_pow_right.mpr (orb.mp s.rim))).symm
theorem tagX : orbit (face M) s.x=outside M := (sameOrb (orb.mp s.rim)).symm
theorem tagStep (d : Flags M k) : s.tag (s.R (J M k d))=s.tag d := by
  rcases d with u|i|i
  · change s.tag (s.enter (face M u))=(orbit (face M) u,s.part u)
    rw [s.partNext, sameOrb (step (face M) u)]
    unfold enter
    split
    · rename_i v; simp [v,b,tag,s.ne,s.tagX]
    · split
      · rename_i v; simp [v,a,tag,s.tagY]
      · rename_i v w; simp [o,tag,v,w]
  · simp only [J,R,b]; split
    · rfl
    · simp [o,tag,s.tagX,s.partX]
  · simp only [J,R,a]; split
    · simp [o,tag,s.tagY,s.partY]
    · rfl

theorem feq {u v : Flags M k} (e : (face s.big).SameCycle (s.put u) (s.put v)) :
    s.tag u=s.tag v := by
  obtain ⟨j,t⟩ := e.exists_nat_pow_eq
  suffices ∀ n : ℕ, ∀ w, ((face s.big)^n) (s.put u)=s.put w → s.tag u=s.tag w from this j v t
  intro n
  induction n with
  | zero => exact fun w g => congrArg s.tag (s.put.injective g)
  | succ n ih =>
    intro w g
    obtain ⟨q,hq⟩ := s.put.surjective (((face s.big)^n) (s.put u))
    rw [pow_succ',mul_apply,←hq,faceStep] at g
    rw [←s.put.injective g,s.tagStep]; exact ih q hq.symm

theorem faceSimple (h : Proper p M) : SimpleFaces s.big := by
  intro d e f v
  obtain ⟨u,rfl⟩ := s.put.surjective d
  obtain ⟨w,rfl⟩ := s.put.surjective e
  have g := s.feq f
  have t := s.veq v
  have left (x : D M) (i : Fin k) (j : vk x=s.path i.val)
      (z : s.tag (o x)=s.tag (a i)) : False := by
    have eq : vk x=vk s.y := by unfold path at j;split at j;exact j; rw [if_neg i.isLt.ne] at j; contradiction
    have r : x=s.y := h.basic.faceSimple _ _ (eqOrb.mp
      ((congrArg Prod.fst z).trans s.tagY.symm)) (eqOrb.mp (Sum.inl.inj eq))
    subst x; simp [tag,o,a,s.partY] at z
  have right (x : D M) (i : Fin k) (j : vk x=s.path (i.val+1))
      (z : s.tag (o x)=s.tag (b i)) : False := by
    have eq : vk x=vk s.x := by
      unfold path at j;rw [if_neg (by omega : i.val+1≠0)] at j
      split at j;exact j;contradiction
    have r : x=s.x := h.basic.faceSimple _ _ (eqOrb.mp
      ((congrArg Prod.fst z).trans s.tagX.symm)) (eqOrb.mp (Sum.inl.inj eq))
    subst x; simp [tag,o,b,s.partX] at z
  apply congrArg s.put
  rcases u with x|i|i <;> rcases w with y|j|j
  · exact congrArg Sum.inl (h.basic.faceSimple x y (eqOrb.mp (congrArg Prod.fst g))
      (eqOrb.mp (Sum.inl.inj t)))
  · exact (left x j t g).elim
  · exact (right x j t g).elim
  · exact (left y i t.symm g.symm).elim
  · rw [Fin.ext (s.path_inj h i.isLt.le j.isLt.le t)]
  · simp [tag] at g
  · exact (right y i t.symm g.symm).elim
  · simp [tag] at g
  · have := s.path_inj h i.isLt j.isLt t; rw [Fin.ext (by omega : i.val=j.val)]

end AddHex.Site
end

section
/- Orbit -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

noncomputable def f := s.put (o s.x)
noncomputable def A := univ.image (fun i : Fin k => s.put (a i))
theorem ain (i : Fin k) : s.put (a i) ∈ s.A := mem_image_of_mem _ (mem_univ i)
theorem memA {d : Flags M k} : s.put d ∈ s.A ↔ ∃ i, a i=d := by simp [A]
theorem ac : s.A.card=k := by
  rw [A,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj (s.put.injective h))
theorem astep (i : Fin k) :
    face s.big (s.put (a i))=if t : i.val+1 < k then s.put (a ⟨i.val+1,t⟩) else s.f := by
  rw [faceStep]; simp only [J,a,b,R];split <;> rfl
theorem bstep (i : Fin k) :
    face s.big (s.put (b i))=if i.val=0 then s.put (o s.y) else
      s.put (b ⟨i.val-1,by omega⟩) := by
  rw [faceStep];simp only [J,a,b,R];split_ifs <;> try rfl
theorem astop : face s.big (s.put (a s.last))=s.f := by
  rw [astep,dif_neg (by simp [last];omega)]
theorem ainFace (i : Fin k) : (face s.big).SameCycle s.f (s.put (a i)) := by
  suffices ∀ n : ℕ, ∀ j : Fin k, j.val+n+1=k → (face s.big).SameCycle s.f (s.put (a j)) from
    this (k-i.val-1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro j h
    rw [show j=s.last by apply Fin.ext; simp [last];omega]
    exact ((step _ _).trans (s.astop.sameCycle _)).symm
  | succ n ih =>
    intro j h
    have l : j.val+1 < k := by omega
    apply sameCycle_apply_right.mp
    rw [s.astep,dif_pos l]; exact ih _ (by simp;omega)

theorem bout (i : Fin k) : s.put (b i) ∈ outside s.big := by
  suffices ∀ n : ℕ, ∀ j : Fin k, j.val+n+1=k → s.put (b j) ∈ outside s.big from
    this (k-i.val-1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro j h
    rw [show j=s.last by apply Fin.ext; simp [last];omega]
    exact memOrb _ _
  | succ n ih =>
    intro j h
    let m : Fin k := ⟨j.val+1,by omega⟩
    have e := (out_step _).mpr (ih m (by simp [m];omega))
    rw [s.bstep,if_neg (by simp [m])] at e
    simpa [m] using e

theorem yout : s.put (o s.y) ∈ outside s.big := by
  have e := (out_step _).mpr (s.bout s.first)
  rwa [s.bstep,if_pos (show s.first.val=0 from rfl)] at e

theorem inner : s.f ∉ outside s.big := by
  intro t
  have g : s.tag (b s.last)=s.tag (o s.x) := s.feq (orb.mp t)
  simp [b,o,tag,s.partX] at g

theorem oldStep (d : D M) : face s.big (s.put (o d))=s.put (s.enter (face M d)) := s.faceStep _
theorem dichotomy {d : D M} (m : d ∈ outside M) :
    zone s.big s.f (s.put (o d)) := by
  obtain ⟨j,rfl⟩ := ((orb.mp s.rim).symm.trans (orb.mp m)).exists_nat_pow_eq
  clear m
  induction j with
  | zero => exact .inl SameCycle.rfl
  | succ j ih =>
    rw [pow_succ',mul_apply]
    have v := zone_right (step _ _) ih
    rw [s.oldStep,enter] at v
    split at v
    · rename_i h; rw [h];exact .inl SameCycle.rfl
    · split at v
      · rename_i h; rw [h];exact .inr (orb.mp s.yout)
      · exact v

theorem oldOutside {d : D M} (m : d ∈ outside M) (n : ¬s.part d) :
    s.put (o d) ∈ outside s.big := by
  rcases s.dichotomy m with e|e
  · have t : s.tag (o s.x)=s.tag (o d) := s.feq e
    simp [o,tag,s.partX,n] at t
  · exact orb.mpr e

theorem onHex (d : D M) : (face s.big).SameCycle s.f (s.put (o d)) ↔ s.part d := by
  constructor
  · intro e
    have t : s.tag (o s.x)=s.tag (o d) := s.feq e
    exact Eq.mp (congrArg Prod.snd t : s.part s.x=s.part d) s.partX
  intro g
  have v : d ∈ outside M := by
    obtain ⟨i,_,rfl⟩ := g
    exact orb.mpr (sameCycle_pow_right.mpr (orb.mp s.rim))
  rcases s.dichotomy v with e|e
  · exact e
  · have t : s.tag (b s.last)=s.tag (o d) := s.feq e
    simp [o,b,tag,g] at t

theorem hex : (orbit (face s.big) s.f).card=6 := by
  let t (i : Fin (6-k)) := s.put (o (((face M)^i.val) s.x))
  have inj : Function.Injective t := by
    intro i j e
    exact Fin.ext (s.fresh i.val j.val i.isLt.le j.isLt.le (Sum.inl.inj (s.put.injective e)))
  have dis : Disjoint s.A (univ.image t) := by
    apply disjoint_left.mpr
    intro x h g; obtain ⟨i,_,rfl⟩ := mem_image.mp g
    simp [t,memA,o,a] at h
  have eq : orbit (face s.big) s.f = s.A ∪ univ.image t := by
    ext d
    rw [orb,mem_union,mem_image (f:=t)]
    constructor
    · intro e
      obtain ⟨(d|i|i),rfl⟩ := s.put.surjective d
      · obtain ⟨j,h,rfl⟩ := (s.onHex d).mp e
        exact .inr ⟨⟨j,h⟩,mem_univ _,rfl⟩
      · exact .inl (s.ain i)
      · exact (s.inner (orb.mpr ((orb.mp (s.bout i)).trans e.symm))).elim
    · rintro (h|⟨i,_,rfl⟩)
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact s.ainFace _
      · exact (s.onHex _).mpr ⟨_,i.isLt,rfl⟩
  rw [eq,card_union_of_disjoint dis,s.ac,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have := s.hi;omega

end AddHex.Site
end

section
/- Val -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

theorem same (d u : D M) :
    s.big.turn.SameCycle (s.put (o d)) (s.put (o u)) ↔ M.turn.SameCycle d u := by
  have g := s.keep.vertex d u
  change s.keep.small.turn.SameCycle d u ↔ _ at g
  rw [s.backTurn] at g
  exact g.symm
theorem a0 : s.big.turn (s.put (a s.first))=s.put (o s.y) := by
  rw [turn]; simp [a,first,R]
theorem bk : s.big.turn (s.put (b s.last))=s.put (o s.x) := by
  rw [turn];simp [b,last,R]; intro h;omega
open scoped Classical in
theorem vertexOld (d : D M) :
    orbit s.big.turn (s.put (o d)) =
      ((orbit M.turn d).image (fun u => s.put (o u))) ∪
      ((if M.turn.SameCycle d s.x then {s.put (b s.last)} else ∅) ∪
       (if M.turn.SameCycle d s.y then {s.put (a s.first)} else ∅)) := by
  classical
  ext v; rw [orb,mem_union,mem_union]
  constructor
  · intro g
    obtain ⟨(u|i|i),rfl⟩ := s.put.surjective v
    · exact .inl (mem_image.mpr ⟨u,orb.mpr ((s.same _ _).mp g),rfl⟩)
    · have e : vk d=s.path i.val := s.veq g
      have z : i=s.first := by
        unfold path at e
        rw [if_neg i.isLt.ne] at e
        split at e
        · exact Fin.ext (by assumption)
        · contradiction
      subst i
      have j := (s.same d s.y).mp (g.trans ((step _ _).trans (s.a0.sameCycle _)))
      right;right;rw [if_pos j];exact mem_singleton_self _
    · have e : vk d=s.path (i.val+1) := s.veq g
      have z : i=s.last := by
        unfold path at e
        rw [if_neg (by omega : i.val+1≠0)] at e
        split at e
        · apply Fin.ext;simp [last];omega
        · contradiction
      subst i
      have j := (s.same d s.x).mp (g.trans ((step _ _).trans (s.bk.sameCycle _)))
      right;left;rw [if_pos j];exact mem_singleton_self _
  · rintro (h|h|h)
    · obtain ⟨u,j,rfl⟩ := mem_image.mp h; exact (s.same _ _).mpr (orb.mp j)
    · split at h
      · rename_i e;rw [mem_singleton.mp h];apply sameCycle_apply_right.mp;rw [s.bk];exact (s.same _ _).mpr e
      · simp at h
    · split at h
      · rename_i e;rw [mem_singleton.mp h];apply sameCycle_apply_right.mp;rw [s.a0];exact (s.same _ _).mpr e
      · simp at h

theorem youtOld : s.y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp s.rim))
open scoped Classical in
theorem oldD (h : Proper p M) (d : D M) :
    degree s.big (s.put (o d))=if M.turn.SameCycle d s.x ∨ M.turn.SameCycle d s.y then 3 else degree M d := by
  have ne : ¬M.turn.SameCycle s.x s.y :=
    fun v => s.ne (h.basic.faceSimple _ _ ((orb.mp s.rim).symm.trans (orb.mp s.youtOld)) v)
  have j : Function.Injective (fun u => s.put (o u)) := fun _ _ t => Sum.inl.inj (s.put.injective t)
  unfold degree; rw [s.vertexOld]
  by_cases a' : M.turn.SameCycle d s.x
  · have ny : ¬ M.turn.SameCycle d s.y := fun v => ne (a'.symm.trans v)
    have z : (orbit M.turn d).card=2 := (deg_eq a').trans s.ends.1
    simp only [if_pos a',if_neg ny,union_empty,if_pos (Or.inl a' : M.turn.SameCycle d s.x ∨ _)]
    rw [union_comm,singleton_union,card_insert_of_notMem,card_image_of_injective _ j,z]
    simp [b,o]
  by_cases y' : M.turn.SameCycle d s.y
  · have z : (orbit M.turn d).card=2 := (deg_eq y').trans s.ends.2
    simp only [if_neg a',if_pos y',empty_union,if_pos (Or.inr y' : M.turn.SameCycle d s.x ∨ _)]
    rw [union_comm,singleton_union,card_insert_of_notMem,card_image_of_injective _ j,z]
    simp [a,o]
  simp [a',y',card_image_of_injective _ j]

theorem two {N : MapData} {u v : D N} (ne : u≠v) (g : N.turn u=v) (t : N.turn v=u) :
    degree N u=2 := by
  have e : orbit N.turn u={u,v} := by
    ext d;rw [orb,mem_insert,mem_singleton]
    constructor
    · intro k
      obtain ⟨n,rfl⟩ := k.exists_nat_pow_eq
      clear k
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ',mul_apply]
        rcases ih with i|i <;> simp [i,g,t]
    · rintro (rfl|rfl)
      · exact SameCycle.rfl
      · exact (step _ _).trans (g.sameCycle _)
  rw [degree,e,card_pair ne]

theorem joint (i j : Fin k) (e : i.val+1=j.val) :
    s.big.turn (s.put (b i))=s.put (a j) ∧ s.big.turn (s.put (a j))=s.put (b i) := by
  rw [turn,turn]
  simp only [b,a,R,dif_pos (show i.val+1 < k by omega),dif_neg (show j.val≠0 by omega)]
  rw [show (⟨i.val+1,by omega⟩ : Fin k) = j from Fin.ext e,show (⟨j.val-1,by omega⟩ : Fin k)=i from Fin.ext (by simp; omega)]; exact ⟨rfl,rfl⟩

theorem newD (i j : Fin k) (e : i.val+1=j.val) :
    degree s.big (s.put (b i))=2 ∧ degree s.big (s.put (a j))=2 := by
  obtain ⟨u,v⟩ := s.joint i j e
  exact ⟨two (by simp [a,b]) u v,two (by simp [a,b]) v u⟩

end AddHex.Site
end

section
/- Valid -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

theorem degY (h : Proper p M) : degree s.big (s.put (a s.first))=3 := by
  have t := deg_eq ((step _ _).trans (s.a0.sameCycle _))
  rw [t,s.oldD h,if_pos (Or.inr SameCycle.rfl)]
theorem degX (h : Proper p M) : degree s.big (s.put (b s.last))=3 := by
  have t := deg_eq ((step _ _).trans (s.bk.sameCycle _))
  rw [t,s.oldD h,if_pos (Or.inl SameCycle.rfl)]
theorem valence (h : Proper p M) : Valence s.big := by
  intro d
  obtain ⟨(u|i|i),rfl⟩ := s.put.surjective d
  · change degree s.big (s.put (o u))=3 ∨ _
    rw [s.oldD h]; split
    · exact .inl rfl
    · rename_i t
      rcases h.valence u with l|⟨l,z,m,g⟩
      · exact .inl l
      have n : ¬s.part z := by
        rintro ⟨j,hj,rfl⟩
        by_cases e : j=0
        · subst j; exact t (.inl g)
        have r := s.mid j (by omega) hj
        have p' := deg_eq g; omega
      exact .inr ⟨by change degree s.big (s.put (o u))=2; rw [s.oldD h,if_neg t];exact l,_,s.oldOutside m n,(s.same _ _).mpr g⟩
  · by_cases e : i.val=0
    · rw [show i=s.first from Fin.ext e]; exact .inl (s.degY h)
    let j : Fin k := ⟨i.val-1,by omega⟩
    have q : j.val+1=i.val := by simp [j]; omega
    exact .inr ⟨(s.newD j i q).2,_,s.bout j,
      ((step _ _).trans ((s.joint j i q).1.sameCycle _)).symm⟩
  · by_cases e : i.val+1 < k
    · exact .inr ⟨(s.newD i ⟨_,e⟩ rfl).1,_,s.bout i,SameCycle.rfl⟩
    rw [show i=s.last from Fin.ext (by simp [last];omega)]
    exact .inl (s.degX h)

theorem basic (h : Proper p M) : Local s.big :=
  ⟨s.inv h,s.loopless h,s.simple h,s.faceSimple h,fun d => (s.valence h d).imp_right And.left⟩

theorem starts (i : Fin k) (h : (face s.big).symm (s.put (a i)) ∉ s.A) : i=s.first := by
  apply Fin.ext
  change i.val=0
  by_contra e
  let j : Fin k := ⟨i.val-1,by omega⟩
  have g : face s.big (s.put (a j))=s.put (a i) := by
    rw [astep,dif_pos (by simp [j];omega),show (⟨j.val+1,by simp [j];omega⟩ : Fin k)=i
      from Fin.ext (by simp [j];omega)]
  apply h; rw [←g,Equiv.symm_apply_apply]; exact s.ain _
theorem endsAt (i : Fin k) (h : face s.big (s.put (a i)) ∉ s.A) : i=s.last := by
  apply Fin.ext;change i.val=k-1
  rw [astep] at h
  split at h
  · exact (h (s.ain _)).elim
  · omega

theorem line : Interval s.big s.A := by
  constructor <;> intro x hx h y hy g <;>
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx <;> obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  · rw [s.starts u h,s.starts v g]
  · rw [s.endsAt u h,s.endsAt v g]

theorem arc (h : Proper p M) : Arc s.big s.f s.A := by
  refine ⟨?_,?_,?_,?_,s.put (a s.last),s.ain _,?_⟩
  · intro d hd; obtain ⟨i,_,rfl⟩ := mem_image.mp hd;exact orb.mpr (s.ainFace _)
  · intro d hd; obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    unfold Shared;rw [flip];exact s.bout _
  · intro d hd hd';obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    by_contra g
    rw [s.starts _ g,s.degY h] at hd'; contradiction
  · intro d hd hd';obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    by_contra g
    rw [s.endsAt _ g,s.astop,f,s.oldD h,if_pos (Or.inl SameCycle.rfl)] at hd';contradiction
  · rw [s.astop,f,s.memA]; simp [o,a]

theorem kept (d : D s.big) : s.keep.S d ↔ ¬ErasedDart s.big s.A d := by
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d <;> change s.saved _ ↔ _ <;>
    simp [ErasedDart,flip,saved_iff,memA,J,a,b,o]
theorem bare (h : Proper p M) : Bare s.big s.keep s.f s.A :=
  ⟨s.basic h,s.arc h,s.inner,s.kept⟩

theorem clean (h : Proper p M) : ExactContact s.big s.f s.A := by
  intro d t g
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d
  · have m : s.tag (o s.x)=s.tag (o x) := s.feq (orb.mp t)
    unfold Shared at g; rw [flip] at g
    have r : s.tag (b s.last)=s.tag (o (M.flip x)) := s.feq (orb.mp g)
    have j : (face M).SameCycle x (M.flip x) := eqOrb.mp
      (((congrArg Prod.fst m).symm.trans s.tagX).trans (congrArg Prod.fst r))
    have u := j.trans (step _ _)
    have v : face M (M.flip x)=M.turn x := by rw [face,mul_apply,h.basic.inv]
    rw [v] at u
    exact (h.basic.move _ (h.basic.faceSimple _ _ u (step _ _)).symm).elim
  · exact s.ain _
  · exact (s.inner (orb.mpr ((orb.mp (s.bout i)).trans (orb.mp t).symm))).elim
theorem cut (h : Proper p M) : Cut s.big s.keep s.f s.A :=
  cleanOfExact (s.bare h) (s.clean h)
theorem root : Rooted s.keep s.f := by
  unfold Rooted; rw [Keep.old_root]
  exact s.dichotomy (memOrb _ _)

end AddHex.Site
end

section
/- Proper -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

open Relation
theorem reach (d : D s.big) : ∃ u : D M,
    ReflTransGen (adjacent s.big) d (s.put (o u)) ∧ ReflTransGen (adjacent s.big) (s.put (o u)) d := by
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d
  · exact ⟨x,.refl,.refl⟩
  · exact ⟨_,facialWalk (s.ainFace i).symm,facialWalk (s.ainFace i)⟩
  · have t := (orb.mp (s.bout i)).symm.trans (orb.mp s.yout)
    exact ⟨_,facialWalk t,facialWalk t.symm⟩

theorem conn (h : Proper p M) : Connected s.big := by
  intro d e
  obtain ⟨x,hx,_⟩ := s.reach d
  obtain ⟨y,_,hy⟩ := s.reach e
  suffices ∀ u v, ReflTransGen (adjacent M) u v →
      ReflTransGen (adjacent s.big) (s.put (o u)) (s.put (o v)) from
    hx.trans ((this x y (h.conn _ _)).trans hy)
  intro u v t
  induction t with
  | refl => exact .refl
  | tail _ g ih =>
    apply ih.tail
    rcases g with e|rfl
    · exact .inl ((s.same _ _).mpr e)
    · exact .inr (s.flip _)

theorem baseProper (h : Proper p M) : Proper p s.keep.small := by rw [s.recovery]; exact h

theorem proper (h : Proper p M) : Proper p s.big := by
  have c := s.cut h
  have q := s.baseProper h
  refine ⟨s.basic h,s.conn h,?_,s.valence h,?_,?_⟩
  · have a := vertexCount c s.line
    have b := faceCount c s.line s.root
    have d := darts c
    have u := q.euler
    unfold Euler at *
    omega
  · intro t e
    by_cases g : t=orbit (face s.big) s.f
    · exact .inr (g.symm ▸ s.hex)
    have u := mem_erase.mpr ⟨g,e⟩
    rw [←mapInside c s.line s.root] at u
    obtain ⟨v,j,rfl⟩ := mem_image.mp u
    rw [card_image_of_injective _ s.keep.inj]; exact q.sizes _ j
  · rw [←pentCount c s.line s.root s.hex]; exact q.count

theorem passage (j : ℕ) (hj : j<6-k) :
    ((face s.big)^j) s.f=s.put (o (((face M)^j) s.x)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have n : ((face M)^(j+1)) s.x ≠ s.x := fun e =>
      by have := s.fresh (j+1) 0 hj.le (by omega) e; omega
    have m : ((face M)^(j+1)) s.x ≠ s.y := fun e =>
      by have := s.fresh (j+1) _ hj.le le_rfl e; omega
    rw [pow_succ',mul_apply,ih (by omega),oldStep,←mul_apply,←pow_succ',enter,if_neg n,if_neg m]
theorem atLast : ((face s.big)^(6-k)) s.f=s.put (a s.first) := by
  have l := s.hi
  have q : 6-k=5-k+1 := by omega
  have v : face M (((face M)^(5-k)) s.x) = s.y := by rw [y,q,pow_succ',mul_apply]
  rw [q,pow_succ',mul_apply,passage _ _ (by omega),oldStep,v,enter,if_neg s.ne.symm,if_pos rfl]

theorem trace (h : Proper p M) : Stretches s.big s.A s.f s.f (s.put (o s.y)) := by
  obtain ⟨x,y,t⟩ := stretches (s.cut h) s.line s.hex
  have v : x∉s.A := fun g => t.inner 0 (by have:=t.short;omega) (.inl g)
  obtain ⟨i,_,e⟩ := mem_image.mp t.back
  change s.put (a i)=(face s.big).symm x at e
  have g : face s.big (s.put (a i))=x := by rw [e, Equiv.apply_symm_apply]
  have z := s.endsAt i (by rw [g]; exact v)
  rw [z,s.astop] at g
  subst x
  have r := t.across
  rw [s.ac,s.atLast,s.flip] at r
  change face s.big (s.put (b s.first))=y at r
  rw [s.bstep,if_pos (show s.first.val=0 from rfl)] at r
  rw [r];exact t
noncomputable def frame (h : Proper p M) : Frame s.big s.keep s.f s.A k :=
  ⟨s.cut h,s.line,s.hex,s.ac,s.x,s.put (o s.y),s.trace h⟩

noncomputable def output (h : Proper p M) : Output s.big s.f s.A p k := by
  let T := s.frame h
  have m := (outsideAfter T.cut s.line s.root T.mark).mpr (.inl T.stretch.here)
  refine ⟨s.keep,T,s.baseProper h,m,?_,?_,fun g => hitAfter g T.cut s.line s.root s.hex⟩
  · have a := (wordAfter T.cut s.line s.root s.hex m).trans (readStrip T.stretch (s.proper h) T.cut)
    rwa [T.len] at a
  · have a := darts T.cut; rwa [T.len] at a

end AddHex.Site
end

section
/- Reverse -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

theorem rightInverse (h : Proper p M) :
    Proper p s.big ∧ ExactContact s.big s.f s.A ∧
    ∃ X : Output s.big s.f s.A p k, X.K.small=M ∧
      SameMarked X.K.small M X.frame.mark s.x := by
  refine ⟨s.proper h,s.clean h,s.output h,s.recovery,Equiv.refl _,?_,?_,rfl⟩
  · exact fun d => DFunLike.congr_fun s.backFlip d
  · exact fun d => DFunLike.congr_fun s.backTurn d
theorem unique (h : Proper p M) {N : MapData} {f : D N} {A : Finset (D N)}
    (Y : Output N f A p k) (e : SameMarked Y.K.small M Y.frame.mark s.x) :
    Isomorphic N s.big := by
  apply Y.reflectIso (s.output h)
  obtain ⟨e,h₁,h₂,h₃⟩ := e
  exact ⟨e,fun d => (h₁ d).trans (DFunLike.congr_fun s.backFlip (e d)).symm,
    fun d => (h₂ d).trans (DFunLike.congr_fun s.backTurn (e d)).symm,h₃⟩

theorem facesBack : inside s.keep.small=inside M := by
  have r : s.keep.small.root=M.root := s.emb.symm_apply_apply _
  unfold inside outside face
  rw [s.backTurn,s.backFlip,r]
  rfl
theorem hitIff (h : Proper p M) : Hit s.big ↔
    ∃ d ∈ outside M, ¬s.part d ∧ ∃ G ∈ inside M, G.card=5 ∧ M.flip d ∈ G := by
  have c := s.cut h
  have g := mapInside c s.line s.root
  rw [s.facesBack] at g
  constructor
  · rintro ⟨d,hd,F,hF,l,r⟩
    have u : F ∈ (inside s.big).erase (orbit (face s.big) s.f) := mem_erase.mpr ⟨fun e => by rw [e,s.hex] at l; contradiction,hF⟩
    rw [←g] at u
    obtain ⟨G,m,rfl⟩ := mem_image.mp u
    rw [card_image_of_injective _ s.keep.inj] at l
    obtain ⟨x,hx,e⟩ := mem_image.mp r
    have v : s.put (o (M.flip x))=d := by
      change s.put (o x)=s.big.flip d at e
      rw [←show s.big.flip (s.put (o x))=s.put (o (M.flip x)) from s.flip _,e,c.localData.inv]
    subst d
    have z : s.tag (b s.last)=s.tag (o (M.flip x)) := s.feq (orb.mp hd)
    refine ⟨_,?_,?_,G,m,l,by rw [h.basic.inv];exact hx⟩
    · have t : outside M=orbit (face M) (M.flip x) := congrArg Prod.fst z
      rw [t];exact memOrb _ _
    · exact fun q => Eq.mpr (congrArg Prod.snd z) q
  · rintro ⟨d,hd,n,G,m,l,r⟩
    have u := mem_image_of_mem (image s.keep.old) m
    rw [g] at u
    refine ⟨_,s.oldOutside hd n,_,(mem_erase.mp u).2,?_,?_⟩
    · exact (card_image_of_injective G s.keep.inj).trans l
    · rw [s.flip];exact mem_image_of_mem s.keep.old r

end AddHex.Site
end

section
/- Loss -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

def touch (M : MapData) (d : D M) :=
  d ∈ outside M ∧ ∃ G ∈ inside M, G.card=5 ∧ M.flip d ∈ G

theorem relate (h : Proper p M) {u : D M} (v : degree M (face M u)=2) :
    touch M (face M u) ↔ touch M u := by
  have e : face M (M.flip (face M u))=M.flip u := by
    rw [face,mul_apply,h.basic.inv]
    exact (h.basic.ofTwo v (tailFlip _).symm (h.basic.move _)).1
  unfold touch
  rw [out_step]
  refine and_congr_right fun _ => exists_congr fun G => and_congr_right fun i =>
    and_congr_right fun _ => ?_
  obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_erase.mp i).2
  exact (show M.flip (face M u) ∈ orbit (face M) d ↔
    face M (M.flip (face M u)) ∈ orbit (face M) d by
      simp only [orb,sameCycle_apply_right]).trans (by rw [e])

theorem lost (h : Proper p M) (no : ¬Hit s.big) {d : D M} (u : touch M d) :
    k=3 ∧ d=face M s.x := by
  have must (v : D M) (g : touch M v) : s.part v := by
    by_contra e
    exact no ((s.hitIff h).mpr ⟨v,g.1,e,g.2⟩)
  obtain ⟨j,hj,rfl⟩ := must d u
  have n : j≠0 := by
    rintro rfl
    have t : touch M ((face M).symm s.x) := by
      rw [←relate h (by rw [Equiv.apply_symm_apply];exact s.ends.1),Equiv.apply_symm_apply]
      exact u
    have b := (s.partNext _).mp (must _ t)
    rw [Equiv.apply_symm_apply] at b
    exact b.elim s.ne fun z => z.1 rfl
  have m : j+1≠6-k := by
    intro q
    have e : face M (((face M)^j) s.x)=s.y := by rw [y,←q,pow_succ',mul_apply]
    have t := (relate h (by rw [e];exact s.ends.2)).mpr u
    rw [e] at t;exact s.partY (must _ t)
  have := s.lo
  exact ⟨by omega,by rw [show j=1 by omega,pow_one]⟩

theorem hitExact (h : Proper p M) (r : Hit M) :
    ¬ Hit s.big ↔ k=3 ∧ ∀ d, touch M d → d=face M s.x := by
  constructor
  · intro g
    obtain ⟨d,i,z⟩ := r
    exact ⟨(s.lost h g (d:=d) ⟨i,z⟩).1,fun _ t => (s.lost h g t).2⟩
  · rintro ⟨e,g⟩ j
    obtain ⟨d,i,n,z⟩ := (s.hitIff h).mp j
    exact n ⟨1,by omega,by rw [pow_one];exact (g d ⟨i,z⟩).symm⟩

end AddHex.Site
end

section
/- Reflect -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

variable {N : MapData} (t : Site N k) (e : D M ≃ D N)
def mirror : Flags M k ≃ Flags N k :=
  Equiv.sumCongr e ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Fin.revPerm) (Fin.revPerm)))
theorem mo (d : D M) : mirror (k:=k) e (o d) = o (e d) := rfl
theorem ma (i : Fin k) : mirror e (a i) = b i.rev := rfl
theorem mb (i : Fin k) : mirror e (b i) = a i.rev := rfl
theorem rlast : s.last.rev=t.first := by apply Fin.ext; simp [last,first]; omega
theorem rfirst : s.first.rev=t.last := by apply Fin.ext; simp [last,first]

variable (rev : ∀ d, N.turn (e (M.turn d))=e d)
  (left : N.turn (e s.x)=t.y) (right : N.turn (e s.y)=t.x)
include rev left right in
theorem revTurn (d : Flags M k) : t.R (mirror e (s.R d))=mirror e d := by
  rcases d with u|i|i
  · change t.R (mirror e (s.enter (M.turn u)))=o (e u)
    have q := rev u
    unfold enter
    split
    · rename_i m
      rw [m,left] at q
      rw [mb,rlast s t];simp [R,a,first,q]
    split
    · rename_i m
      rw [m,right] at q
      rw [ma,rfirst s t];simp [R,b,last,q];intro h;omega
    rename_i x y
    have j : e u≠t.x := fun h => y (e.injective (N.turn.injective (q.trans (h.trans right.symm))))
    have l : e u≠t.y := fun h => x (e.injective (N.turn.injective (q.trans (h.trans left.symm))))
    rw [mo]; simp [R,o,enter,q,j,l]
  · change t.R (mirror e (s.R (a i)))=b i.rev
    by_cases h : i.val=0
    · rw [show i=s.first from Fin.ext h,rfirst s t]
      change t.R (mirror e (o s.y))=_
      rw [mo];simp [R,o,right,enter]
    simp only [R,a,dif_neg h]
    change t.R (a (Fin.rev (⟨i.val-1,by omega⟩ : Fin k)))=_
    simp [R,a,b,Fin.rev]
    have u : (i.val-1+1)=i.val := by omega
    simp only [u,if_neg (by omega : k-i.val≠0)]
    congr 3
  · change t.R (mirror e (s.R (b i)))=a i.rev
    by_cases h : i.val+1 < k
    · simp only [R,b,dif_pos h]
      change t.R (b (Fin.rev (⟨i.val+1,h⟩ : Fin k)))=_
      simp [R,b,a,Fin.rev]
      rw [dif_pos (by omega)];congr;omega
    rw [show i=s.last from Fin.ext (by simp [last];omega),rlast s t]
    have n : ¬s.last.val+1 < k := by simp [last];omega
    simp only [R,b,dif_neg n,mo]
    simp [o,left,enter,t.ne.symm]

end AddHex.Site
end

section
/- Symm -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

variable {N : MapData} (t : Site N k) (e : D M ≃ D N)
  (flipE : ∀ d, e (M.flip d)=N.flip (e d))
  (rev : ∀ d, N.turn (e (M.turn d))=e d)
  (right : N.turn (e s.y)=t.x)
include flipE rev right in
theorem swapped (h : Proper p N) : N.turn (e s.x)=t.y := by
  have g (d : D M) : face N (N.turn (e (face M d)))=N.turn (e d) := by
    change face N (N.turn (e (M.turn (M.flip d))))=_
    rw [rev,flipE,face,mul_apply,h.basic.inv]
  have q (n : ℕ) : ((face N)^n) (N.turn (e (((face M)^n) s.x)))=N.turn (e s.x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ' (face M),pow_succ (face N),mul_apply,mul_apply,g,ih]
  rw [y,←right]; exact (q _).symm

include flipE rev right in
theorem reflection (h : Proper p N) : Isomorphic s.big t.big := by
  let E := s.put.symm.trans ((mirror e).trans t.put)
  have go (d : Flags M k) : E (s.put d)=t.put (mirror e d) := by simp [E]
  refine ⟨E,?_,.inr ⟨?_,?_⟩⟩
  · intro d
    obtain ⟨(u|i|i),rfl⟩ := s.put.surjective d <;> rw [flip,go,go,flip]
    · exact congrArg (fun w => t.put (o w)) (flipE u)
    · rfl
    · rfl
  · intro d
    obtain ⟨u,rfl⟩ := s.put.surjective d
    apply t.big.turn.injective
    rw [Equiv.apply_symm_apply,s.turn,go,t.turn,go,s.revTurn t e rev
      (s.swapped t e flipE rev right h) right]
  · change (face t.big).SameCycle (t.big.flip (E (s.put (b s.last)))) t.big.root
    rw [go,mb,flip]
    exact (orb.mp (t.bout _)).symm

end AddHex.Site
end

section
/- Track -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

structure Track (M : MapData) (n : ℕ) where
  d : ℕ → D M
  exposed : ∀ i ≤ n, d i ∈ outside M
  stepF : ∀ i < n, face M (d i)=d (i+1)
  distinct : ∀ i j, i ≤ n → j ≤ n → d i=d j → i=j

namespace Track
variable (u : Track M n)

include u in
theorem length : n < (outside M).card := by
  have z : (range (n+1)).image u.d ⊆ outside M := by
    intro d e
    obtain ⟨i,g,rfl⟩ := mem_image.mp e
    exact u.exposed i (Nat.le_of_lt_succ (mem_range.mp g))
  have a := card_le_card z
  rw [card_image_iff.mpr (by
    intro i g j f
    exact u.distinct i j (Nat.le_of_lt_succ (mem_range.mp g)) (Nat.le_of_lt_succ (mem_range.mp f))),
    card_range] at a
  exact a

theorem walk (q j : ℕ) (e : q+j ≤ n) : ((face M)^j) (u.d q)=u.d (q+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',mul_apply,ih (by omega),u.stepF _ (by omega),Nat.add_assoc]

def block (u : Track M n) (q : ℕ) : Prop :=
  degree M (u.d q)=2 ∧ degree M (u.d n)=2 ∧ ∀ i, q < i → i < n → degree M (u.d i)=3

def site (a : 3 ≤ k) (b : k≤5) (l : q+(6-k)=n) (w : u.block q) : Site M k where
  lo := a
  hi := b
  x := u.d q
  rim := u.exposed q (by omega)
  short := by have := u.length; omega
  ends := ⟨w.1,by rw [u.walk _ _ l.le,l];exact w.2.1⟩
  mid := by intro j g f; rw [u.walk _ _ (by omega)]; exact w.2.2 _ (by omega) (by omega)
  fresh := by
    intro i j g f t
    rw [u.walk _ _ (by omega),u.walk _ _ (by omega)] at t
    exact Nat.add_left_cancel (u.distinct _ _ (by omega) (by omega) t)

variable (s : Site M k) (l : q+(6-k)=n) (x : s.x=u.d q)
include l x in
theorem lastOld : s.y=u.d n := by rw [y,x,u.walk _ _ l.le,l]
include l x in
theorem untouched (i : ℕ) (e : i < q) : ¬ s.part (u.d i) := by
  rintro ⟨j,h,g⟩
  rw [x,u.walk _ _ (by omega)] at g
  have := u.distinct _ _ (by omega) (by omega) g
  omega
end Track
end AddHex
end

section
/- Feed -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

namespace Track
variable (u : Track M n) (s : Site M k)

def penult (s : Site M k) : Fin k := ⟨k-2,by have := s.lo;omega⟩
theorem diff : penult s ≠ s.last := by
  intro g; have a := congrArg Fin.val g; have := s.lo
  simp only [penult,last] at a; omega
noncomputable def follow (q i : ℕ) :=
  if i < q then s.put (o (u.d i)) else if i=q then s.put (b s.last) else s.put (b (penult s))

section
variable (l : q+(6-k)=n) (x : s.x=u.d q)
include l x in
theorem advance (i : ℕ) (e : i < q+1) :
    face s.big (u.follow s q i)=u.follow s q (i+1) := by
  have v := s.hi
  by_cases f : i < q
  · have m : u.d (i+1)≠s.y := by
      rw [u.lastOld s l x]
      intro g;have := u.distinct _ _ (by omega) le_rfl g;omega
    rw [follow,if_pos f,oldStep,u.stepF _ (by omega),enter,if_neg m,follow,x]
    by_cases t : i+1=q
    · rw [t,if_pos rfl,if_neg (lt_irrefl _),if_pos rfl]
    have g : u.d (i+1)≠u.d q := fun a => t (u.distinct _ _ (by omega) (by omega) a)
    rw [if_neg g,if_pos (by omega)]
  rw [show i=q by omega]
  simp [follow,bstep,last,penult,show k-1≠0 by have:=s.lo;omega]
  exact congrArg b (Fin.ext (by simp [Nat.sub_sub]))

end
noncomputable def feed (l : q+(6-k)=n) (x : s.x=u.d q) : Track s.big (q+1) where
  d := u.follow s q
  exposed := by
    intro i _
    unfold follow
    split
    · rename_i g
      exact s.oldOutside (u.exposed _ (by omega)) (u.untouched s l x i g)
    split <;> exact s.bout _
  stepF := u.advance s l x
  distinct := by
    intro i j g f m
    unfold follow at m
    split_ifs at m <;> simp only [Equiv.apply_eq_iff_eq,o,b,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,diff,Ne.symm (diff s)] at m
    all_goals first | contradiction | omega | exact u.distinct _ _ (by omega) (by omega) m
end Track
end AddHex
end

section
/- FeedDegree -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

namespace Track
variable (u : Track M n) (s : Site M k) (l : q+(6-k)=n) (x : s.x=u.d q)
def deg (u : Track M n) (i : ℕ) := degree M (u.d i)
theorem feedEnd (h : Proper p M) :
    (u.feed s l x).deg q=3 ∧ (u.feed s l x).deg (q+1)=2 := by
  have m := s.lo
  have g := (s.newD (penult s) s.last (by simp [penult,last];omega)).1
  simp [deg,feed,follow,s.degX h,g]
theorem feedOld (h : Proper p M) (i : ℕ) (e : i < q) :
    (u.feed s l x).deg i=u.deg i := by
  have m := s.hi
  have dis (j : ℕ) (l' : q ≤ j) (l'' : j ≤ n) : ¬ M.turn.SameCycle (u.d i) (u.d j) := by
    intro r
    have t := h.basic.faceSimple _ _ ((orb.mp (u.exposed i (by omega))).symm.trans
      (orb.mp (u.exposed j l''))) r
    have := u.distinct i j (by omega) l'' t
    omega
  have a : ¬M.turn.SameCycle (u.d i) s.x := by rw [x];exact dis q le_rfl (by omega)
  have b : ¬M.turn.SameCycle (u.d i) s.y := by rw [u.lastOld s l x];exact dis n (by omega) le_rfl
  simp [deg,feed,follow,e,s.oldD h,a,b]
end Track

/-- Remaining slots in right-to-left order. The next slot uses one new edge,
so the number of required old edges is 5-k. -/
def Fits (w : ℕ → ℕ) : ℕ → List ℕ → Prop
  | q, [] => q=0
  | q, k::ks => 3 ≤ k ∧ k≤4 ∧ ∃ r, r+(5-k)=q ∧ w r=2 ∧
    (∀ i, r < i → i < q → w i=3) ∧ Fits w r ks

theorem fits_transport {w z : ℕ → ℕ} {ks : List ℕ} (f : Fits w q ks)
    (g : ∀ i, i < q → z i=w i) : Fits z q ks := by
  induction ks generalizing q with
  | nil => exact f
  | cons k ks ih =>
    obtain ⟨a,b,r,l,h,t,v⟩ := f
    exact ⟨a,b,r,l,(g r (by omega)).trans h,fun i u e => (g i e).trans (t i u e),
      ih v (fun i e => g i (by omega))⟩
end AddHex
end

section
/- Rows -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

/-- The history uses the actual growing maps and the forced new track.
Every stage has a deletion certificate with the exact marked input. -/
inductive Builds (p : ℕ) : {M : MapData} → {n : ℕ} → Track M n → List ℕ → MapData → Prop
| done {M : MapData} {n : ℕ} (u : Track M n) (h : Proper p M) : Builds p u [] M
| add {M : MapData} {n q k : ℕ} {ks : List ℕ} {N : MapData} (u : Track M n) (s : Site M k)
    (l : q+(6-k)=n) (x : s.x=u.d q)
    (h : Proper p M) (g : Proper p s.big)
    (c : ExactContact s.big s.f s.A)
    (X : Output s.big s.f s.A p k)
    (back : X.K.small=M) (mark : SameMarked X.K.small M X.frame.mark s.x)
    (tail : Builds p (u.feed s l x) ks N) : Builds p u (k::ks) N

theorem buildRow (h : Proper p M) (u : Track M n) (a : 3 ≤ k) (b : k≤5)
    (l : q+(6-k)=n) (w : u.block q) {ks : List ℕ} (v : Fits u.deg q ks) :
    ∃ N, Builds p u (k::ks) N ∧ Proper p N ∧ N.size=M.size+2*(k::ks).sum := by
  induction ks generalizing M n q k with
  | nil =>
    let s := u.site a b l w
    obtain ⟨g,c,X,r,m⟩ := s.rightInverse h
    refine ⟨s.big,.add u s l rfl h g c X r m (.done _ g),g,?_⟩
    have t := X.size
    rw [r] at t
    simpa using t.symm
  | cons j js ih =>
    let s := u.site a b l w
    obtain ⟨g,c,X,r,m⟩ := s.rightInverse h
    let z := u.feed s l rfl
    obtain ⟨aj,bj,f,eq,st,mid,rem⟩ := v
    have deg : ∀ i, i < q → z.deg i=u.deg i := u.feedOld s l rfl h
    have e : z.deg q=3 ∧ z.deg (q+1)=2 := u.feedEnd s l rfl h
    have nextB : z.block f := by
      refine ⟨(deg f (by omega)).trans st,e.2,?_⟩
      intro i t y
      by_cases o : i=q
      · subst i;exact e.1
      exact (deg i (by omega)).trans (mid i t (by omega))
    obtain ⟨N,B,G,L⟩ := ih g z aj (by omega) (by omega : f+(6-j)=q+1)
      nextB (fits_transport rem (fun i t => deg i (by omega)))
    refine ⟨N,.add u s l rfl h g c X r m B,G,?_⟩
    have t := X.size
    rw [r] at t
    rw [List.sum_cons];omega
end AddHex
end

section
/- ArcTrack -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

theorem powersDistinct {x : D M} (d : x ∈ outside M) {i j : ℕ}
    (b : j < (outside M).card) (a : i < j) (e : ((face M)^i) x=((face M)^j) x) : False := by
  let S := (range j).image (fun r => ((face M)^r) x)
  have cover (m : ℕ) : ((face M)^m) x ∈ S := by
    induction m with
    | zero => exact mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    | succ m ih =>
      obtain ⟨r,t,g⟩ := mem_image.mp ih
      change ((face M)^r) x=((face M)^m) x at g
      rw [pow_succ',mul_apply,←g,←mul_apply,←pow_succ']
      by_cases v : r+1=j
      · rw [v];exact mem_image.mpr ⟨i,mem_range.mpr a,e⟩
      exact mem_image.mpr ⟨r+1,mem_range.mpr (by have := mem_range.mp t;omega),rfl⟩
  have u : outside M ⊆ S := by
    intro y m
    obtain ⟨r,rfl⟩ := ((orb.mp d).symm.trans (orb.mp m)).exists_nat_pow_eq
    exact cover r
  have z := (card_le_card u).trans (show S.card ≤ j from card_image_le.trans (card_range j).le)
  omega

def path {x : D M} (d : x ∈ outside M) (l : n < (outside M).card) : Track M n where
  d := fun i => ((face M)^i) x
  exposed := fun _ _ => orb.mpr (sameCycle_pow_right.mpr (orb.mp d))
  stepF := by intro i _; rw [pow_succ',mul_apply]
  distinct := by
    intro i j t m e
    exact le_antisymm (le_of_not_gt fun a => powersDistinct d (t.trans_lt l) a e.symm)
      (le_of_not_gt fun a => powersDistinct d (m.trans_lt l) a e)

theorem atWord (x : D M) (i : ℕ) (m : i < (outside M).card) :
    (boundaryWord M x)[i]?=some (degree M (((face M)^i) x)) := by
  simp [boundaryWord,m]
end AddHex
end

section
/- Both -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

variable {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem admissible (a : 3 ≤ k) (b : k≤5) :
    ∃ s : Site X.K.small k, s.x=X.frame.mark := by
  let x := X.frame.mark
  let L := ((boundaryWord M X.frame.y).take ((outside M).card-k)).drop 1
  have w : boundaryWord X.K.small x=(2 :: List.replicate (5-k) 3) ++ (2::L) := X.word
  have v := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,
    List.length_cons,List.length_replicate] at v
  have l : 6-k < (outside X.K.small).card := by omega
  have atD (i : ℕ) (t : i≤6-k) :
      some (degree X.K.small (((face X.K.small)^i) x)) =
      ((2 :: List.replicate (5-k) 3) ++ (2::L))[i]? := by
    rw [←w,atWord _ _ (t.trans_lt l)]
  refine ⟨⟨a,b,x,X.marked,l,⟨?_,?_⟩,?_,(path X.marked l).distinct⟩,rfl⟩
  · simpa using atD 0 (by omega)
  · have z := atD (6-k) le_rfl
    rw [List.getElem?_append_right (by simp;omega),show 6-k-(2 :: List.replicate (5-k) 3).length=0
      by simp;omega] at z
    simpa using z
  · intro i g m
    have z := atD i m.le
    rw [List.getElem?_append_left (by simp;omega)] at z
    cases i with
    | zero => omega
    | succ j => simpa [show j<5-k by omega] using z

theorem bothWays (a : 3 ≤ k) (b : k≤5) :
    ∃ s : Site X.K.small k, s.x=X.frame.mark ∧ Proper p s.big ∧
      s.keep.small=X.K.small ∧ Isomorphic M s.big ∧
      ∃ e : D M ≃ D s.big, (∀ d, e (M.flip d)=s.big.flip (e d)) ∧
        (∀ d, e (M.turn d)=s.big.turn (e d)) ∧
        (∀ d, e (X.K.old d)=s.put (o d)) ∧
        (∀ i : ℕ, i < k → e (X.frame.point i)=(s.frame X.proper).point i) := by
  obtain ⟨s,g⟩ := admissible X a b
  have r : SameMarked X.K.small X.K.small X.frame.mark s.x :=
    ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,g.symm⟩
  let T := s.frame X.proper
  let e : D X.K.small ≃ D s.keep.small := Equiv.refl _
  have h₁ : ∀ d, e (X.K.small.flip d)=s.keep.small.flip (e d) :=
    fun d => (DFunLike.congr_fun s.backFlip d).symm
  have h₂ : ∀ d, e (X.K.small.turn d)=s.keep.small.turn (e d) :=
    fun d => (DFunLike.congr_fun s.backTurn d).symm
  exact ⟨s,g,s.proper X.proper,s.recovery,s.unique X.proper X r,X.frame.lift T e,
    X.frame.liftFlip T e h₁,X.frame.liftTurn T e h₁ h₂ g.symm,
    X.frame.old T e,fun _ l => X.frame.along T e l⟩
end AddHex
end

section
/- Deterministic -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

theorem site_eq {s t : Site M k} (e : s.x=t.x) : s=t := by
  cases s;cases t;cases e;rfl

theorem deterministic {u : Track M n} {ks : List ℕ} {N L : MapData}
    (h : Builds p u ks N) (g : Builds p u ks L) : N=L := by
  induction h generalizing L with
  | done u h => cases g; rfl
  | @add M n q k ks N u s l x h v c X r m tail ih =>
    cases g with
    | @add _ _ j _ _ _ _ t l' y h' v' c' X' r' m' R =>
      have a : j=q := by omega
      subst j
      have b := site_eq (x.trans y.symm)
      subst t
      exact ih R

theorem strip {x : D M} (h : Proper p M) (d : x ∈ outside M)
    (length : n < (outside M).card) (a : 3 ≤ k) (b : k ≤ 5)
    (l : q+(6-k)=n)
    (w : (path d length).block q) {ks : List ℕ} (v : Fits (path d length).deg q ks) :
    ∃! N, Builds p (path d length) (k::ks) N ∧
      Proper p N ∧ N.size=M.size+2*(k::ks).sum := by
  obtain ⟨N,B,g,C⟩ := buildRow h _ a b l w v
  exact ⟨N,⟨B,g,C⟩,fun _ u => deterministic u.1 B⟩
end AddHex
end

section
/- Interface -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)

theorem reroot : Rooted X.K f := by
  rcases (faceCriterion X.frame.cut.toBare X.frame.line).mp (orb.mp X.marked) with t|t
  · exact .inl (X.frame.stretch.here.trans t.symm)
  · exact t.1

theorem live {d : D X.K.small} (m : d ∈ outside X.K.small) (h : degree X.K.small d=3) :
    degree M (X.K.old d)=3 ∧ (∀ z, ErasedDart M A z → ¬ M.turn.SameCycle (X.K.old d) z) := by
  have c := X.frame.cut
  have e (z : D M) (r : ErasedDart M A z) (t : M.turn.SameCycle (X.K.old d) z) : False := by
    have u := (atEnd c X.frame.line X.reroot r t.symm).2.1
    omega
  refine ⟨?_,e⟩
  · rw [labelRule c X.frame.line X.reroot m,label] at h
    split at h <;> first | contradiction | exact h
theorem pairStep {d : D X.K.small} (h₂ : degree X.K.small (face X.K.small d)=3) :
    X.K.old (face X.K.small d)=face M (X.K.old d) := by
  have c := X.frame.cut
  · rw [advanceRule c,advance]
    split
    · rename_i v
      have z := (advanceRule c d)
      rw [advance,if_pos v] at z
      have g : M.turn.SameCycle (face M (X.K.old d)) (X.K.old (face X.K.small d)) := by
        rw [z,show ∀ u, face M (M.flip u)=M.turn u from fun u => by rw [face,mul_apply,c.localData.inv]]
        exact step _ _
      exact False.elim (by
        have u := (atEnd c X.frame.line X.reroot v g).2.1
        omega)
    · rfl
end Disk.Output
end

section
/- NewArc -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)

theorem newArc (a : 3 ≤ k) (b : k≤5) {d : D X.K.small}
    (u : (face M).SameCycle f (X.K.old d)) :
    ∃ j : ℕ, j<6-k ∧ ((face X.K.small)^j) X.frame.mark=d := by
  obtain ⟨s,g⟩ := admissible X a b
  let F := fun i : ℕ => X.K.old (((face X.K.small)^i) X.frame.mark)
  have t := X.frame.stretch
  have v : (range (6-k)).image F ⊆ orbit (face M) f \ A := by
    intro z h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    have w : i<6-A.card := by rw [X.frame.len];exact mem_range.mp m
    have h (j : ℕ) : F j=(advance M A)^[j] (X.K.old X.frame.mark) := by
      unfold F
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ',mul_apply,advanceRule X.frame.cut,ih,Function.iterate_succ_apply']
    rw [h,straight t.inner i w]
    exact mem_sdiff.mpr ⟨orb.mpr (sameCycle_pow_right.mpr t.here),fun r => t.inner i w (.inl r)⟩
  have e := eq_of_subset_of_card_le v (by
    rw [card_sdiff_of_subset X.frame.cut.arc.sub,X.frame.hex,X.frame.len,
      card_image_iff.mpr (by
        intro i m j n r
        have l := X.K.inj r
        exact s.fresh i j (mem_range.mp m).le (mem_range.mp n).le (by rw [g];exact l)),card_range])
  have l : X.K.old d ∈ orbit (face M) f \ A :=
    mem_sdiff.mpr ⟨orb.mpr u,fun r => safe X.frame.cut.toBare d (.inl r)⟩
  rw [←e] at l
  obtain ⟨j,z,r⟩ := mem_image.mp l
  exact ⟨j,mem_range.mp z,X.K.inj r⟩

theorem disjointGuard {z : D M} (hz : z ∈ vertices M A) {d : D X.K.small}
    (m : d ∈ outside X.K.small) (h : degree X.K.small d=3) :
    ¬M.turn.SameCycle (X.K.old d) z := by
  intro v
  have e := (X.live m h).2
  rcases (vert _).mp hz with r|r
  · exact e _ (.inl r) v
  have t := tailFlip ((face M).symm z)
  rw [Equiv.apply_symm_apply] at t
  exact e _ (.inr (by rw [X.frame.cut.localData.inv];exact r)) (v.trans t.symm)
end Disk.Output
end

section
/- PassGuard -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)

variable (a : 3 ≤ k) (b : k≤5) {z : D M} (m : z ∈ vertices M A) (guard : Guard M z)
include a b m guard in
theorem badIff (d : D X.K.small) :
    (d ∈ outside X.K.small ∧ degree X.K.small d=3 ∧
      degree X.K.small (face X.K.small d)=3) ↔ k=3 ∧ d=face X.K.small X.frame.mark := by
  obtain ⟨s,g⟩ := admissible X a b
  constructor
  · rintro ⟨r,h,h'⟩
    have r' := (out_step _).mpr r
    have u := (outsideAfter X.frame.cut X.frame.line X.reroot d).mp r
    have v : (face M).SameCycle f (X.K.old d) := by
      rcases u with t|t
      · exact t
      have e := X.pairStep h'
      have q := (X.live r' h').1
      rw [e] at q
      rcases guard _ (orb.mpr t) (X.live r h).1 q with j|j
      · exact (X.disjointGuard m r h j).elim
      · rw [←e] at j
        exact (X.disjointGuard m r' h' j).elim
    obtain ⟨i,t,rfl⟩ := X.newArc a b v
    have n : i≠0 := by
      intro c; rw [c,pow_zero,one_apply,←g,s.ends.1] at h;contradiction
    have u' : i+1≠6-k := by
      intro c
      rw [←mul_apply,←pow_succ',c,←g,s.ends.2] at h'
      contradiction
    exact ⟨by omega,by rw [show i=1 by omega,pow_one]⟩
  · rintro ⟨e,rfl⟩
    rw [←g]
    refine ⟨(out_step _).mpr s.rim,?_,?_⟩
    · simpa using s.mid 1 (by omega) (by omega)
    · simpa [pow_succ',mul_apply] using s.mid 2 (by omega) (by omega)

include a b m guard in
theorem passGuard :
    Guard X.K.small (((face X.K.small)^(5-k)) X.frame.mark) := by
  intro d r h h'
  obtain ⟨e,t⟩ := (X.badIff a b m guard d).mp ⟨r,h,h'⟩
  right
  rw [t,show 5-k=1+1 by omega,pow_succ',mul_apply,pow_one]
end Disk.Output
end

section
/- Carry -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)

theorem otherFace {N : MapData} (h : Local N) {d : D N} (m : d ∈ outside N) :
    N.flip d ∉ outside N := by
  intro u
  have t := (out_step _).mpr u
  have v : face N (N.flip d)=N.turn d := by rw [face,mul_apply,h.inv]
  rw [v] at t
  exact h.move _ (h.faceSimple _ _ ((orb.mp t).symm.trans (orb.mp m)) (step _ _).symm)

theorem oldFace {d : D X.K.small} (h : d ∈ outside X.K.small) :
    (orbit (face X.K.small) (X.K.small.flip d)).image X.K.old =
      orbit (face M) (M.flip (X.K.old d)) := by
  have t := mt (outsideAfter X.frame.cut X.frame.line X.reroot (X.K.small.flip d)).mpr
    (otherFace X.proper.basic h)
  rw [imageFace X.frame.cut X.frame.line t,X.K.flip]

noncomputable def nextD := ((face X.K.small)^(5-k)) X.frame.mark
theorem nextRim : X.nextD ∈ outside X.K.small :=
  orb.mpr (sameCycle_pow_right.mpr (orb.mp X.marked))

theorem nextFace (a : 3 ≤ k) (b : k≤5) :
    (orbit (face X.K.small) (X.K.small.flip X.nextD)).image X.K.old =
      orbit (face M) (M.flip X.frame.y) := by
  obtain ⟨s,g⟩ := admissible X a b
  have r : face X.K.small X.nextD = s.y := by
    rw [nextD,←g,Site.y,show 6-k=5-k+1 by omega,pow_succ',mul_apply]
  have h : degree X.K.small (face X.K.small X.nextD)=2 := by rw [r];exact s.ends.2
  have z := X.proper.basic
  have t : face X.K.small (X.K.small.flip (face X.K.small X.nextD))=X.K.small.flip X.nextD := by
    rw [face,mul_apply,z.inv]
    exact (z.ofTwo h (tailFlip _).symm (z.move _)).1
  have e := sameOrb (step (face X.K.small) (X.K.small.flip (face X.K.small X.nextD)))
  rw [t] at e
  rw [←e, X.oldFace ((out_step _).mpr X.nextRim),X.frame.endMark, r,Site.y,g]
end Disk.Output
end

section
/- Continue -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)

/-- A second cut needs the interval and its length, but no additional
separation, contact, guard or face-size test in the smaller map. -/
theorem continueStrip (a : 3 ≤ k) (b : k≤5) {z : D M} (m : z ∈ vertices M A) (guard : Guard M z)
    (hex : (orbit (face M) (M.flip X.frame.y)).card=6)
    {B : Finset (D X.K.small)} (mem : X.K.small.flip X.nextD ∈ B)
    (arc : Arc X.K.small (X.K.small.flip X.nextD) B) (line : Interval X.K.small B)
    (big : 3 ≤ B.card) :
    Nonempty (Output X.K.small (X.K.small.flip X.nextD) B p B.card) := by
  have c := congrArg Finset.card (X.nextFace a b)
  rw [card_image_of_injective _ X.K.inj,hex] at c
  have r := X.passGuard a b m guard
  have j : X.K.small.turn.SameCycle X.nextD (face X.K.small (X.K.small.flip X.nextD)) := by
    rw [face,mul_apply,X.proper.basic.inv];exact step _ _
  apply lossless X.proper arc (otherFace X.proper.basic X.nextRim) c big line
    (s:=face X.K.small (X.K.small.flip X.nextD)) (mem_union_right _ (mem_image_of_mem _ mem))
  intro d u h e
  exact (r d u h e).imp (fun t => t.trans j) (fun t => t.trans j)
end Disk.Output
end

section
/- Slot -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

structure Slot (M : MapData) (d : D M) (k : ℕ) : Prop where
  outer : d ∈ outside M
  pos : 0 < k
  left : degree M d=3
  right : degree M (((face M)^k) d)=3
  mid : ∀ i : ℕ, 0 < i → i < k → degree M (((face M)^i) d)=2

namespace Slot
variable {d : D M} (w : Slot M d k) (h : Local M)
def rev (M : MapData) (d : D M) (i : ℕ) := M.flip (((face M)^i) d)
def block (M : MapData) (d : D M) (k : ℕ) := (range k).image (rev M d)
theorem mem {i : ℕ} (l : i < k) : rev M d i ∈ block M d k :=
  mem_image.mpr ⟨_,mem_range.mpr l,rfl⟩
include w h in
theorem share {x : D M} (v : x ∈ block M d k) : Shared M x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp v
  rw [Shared,rev,h.inv]
  exact orb.mpr (sameCycle_pow_right.mpr (orb.mp w.outer))
include w h in
theorem link (i : ℕ) (l : i+1 < k) : face M (rev M d (i+1))=rev M d i := by
  have a := w.mid (i+1) (by omega) l
  rw [pow_succ',mul_apply] at a
  unfold rev
  rw [pow_succ',mul_apply,show ∀ t, face M (M.flip t)=M.turn t by
    intro t; rw [face,mul_apply,h.inv]]
  exact (h.ofTwo a (tailFlip _).symm (h.move _)).1
include w h in
theorem noNext : face M (M.flip d) ∉ block M d k := by
  intro t
  have a := h.joint (w.share h (mem w.pos)) (w.share h t)
  change degree M (face M (M.flip d))=2 at a
  rw [face,mul_apply,h.inv,←deg_eq (step _ _),w.left] at a
  contradiction
include w in
theorem stopBack {i : ℕ} (l : i+1=k) : degree M (rev M d i)=3 := by
  have t := w.right
  rw [←l,pow_succ',mul_apply] at t
  exact (deg_eq (tailFlip _)).trans t
include w h in
theorem sub : block M d k ⊆ orbit (face M) (M.flip d) := by
  intro x m
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have l := mem_range.mp r
  clear r m
  induction i with
  | zero => exact memOrb _ _
  | succ i ih =>
    rw [orb,←sameCycle_apply_right (f:=face M),w.link h i l]
    exact orb.mp (ih (by omega))
end Slot
end AddHex
end

section
/- Block -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

namespace Slot
variable {d : D M} (w : Slot M d k) (h : Local M)
include w in
theorem count : (block M d k).card=k := by
  have sep (i j : ℕ) (a : i < j) (b : j < k) (e : rev M d i = rev M d j) : False := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le a.le
    unfold rev at e
    rw [pow_add,mul_apply] at e
    have eq := ((face M)^i).injective (M.flip.injective e)
    have z := w.mid t (by omega) (by omega)
    rw [←eq,w.left] at z
    contradiction
  rw [block,card_image_iff.mpr (by
    intro i a j b e
    exact le_antisymm (le_of_not_gt fun t => sep j i t (mem_range.mp a) e.symm)
      (le_of_not_gt fun t => sep i j t (mem_range.mp b) e)),card_range]

include w h in
theorem before {x : D M} (m : x ∈ block M d k) (t : (face M).symm x ∉ block M d k) :
    x=rev M d (k-1) := by
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have l := mem_range.mp r
  by_cases a : i+1 < k
  · exfalso;apply t;rw [←w.link h i a,Equiv.symm_apply_apply];exact mem a
  rw [show k-1=i by omega]

include w h in
theorem after {x : D M} (m : x ∈ block M d k) (t : face M x ∉ block M d k) :
    x=M.flip d := by
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have l := mem_range.mp r
  cases i with
  | zero => rfl
  | succ i =>
    exfalso;apply t;rw [w.link h i l];exact mem (by omega)

include w h in
theorem interval : Interval M (block M d k) :=
  ⟨fun _ m t _ n u => (w.before h m t).trans (w.before h n u).symm,
   fun _ m t _ n u => (w.after h m t).trans (w.after h n u).symm⟩

include w h in
theorem arc : Arc M (M.flip d) (block M d k) := by
  refine ⟨w.sub h,fun _ m => w.share h m,?_,?_,_,mem w.pos,w.noNext h⟩
  · intro x m t
    by_contra u
    rw [w.before h m u,w.stopBack (by have := w.pos;omega)] at t
    contradiction
  · intro x m t
    by_contra u
    rw [w.after h m u,face,mul_apply,h.inv,←deg_eq (step _ _),w.left] at t
    contradiction
end Slot
end AddHex
end

section
/- WordSlot -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

namespace Slot
variable {d : D M} (w : Slot M d k) (h : Local M)
theorem atStart (l : 0 < k) : M.flip d ∈ block M d k := mem l
include w in
theorem cut (g : Proper p M) (a : 3 ≤ k)
    (guard : Guard M d) (hex : (orbit (face M) (M.flip d)).card=6) :
    Nonempty (Output M (M.flip d) (block M d k) p k) := by
  have u := g.basic
  have t : M.turn.SameCycle d (face M (M.flip d)) := by
    rw [face,mul_apply,u.inv];exact step _ _
  have m : face M (M.flip d) ∈ vertices M (block M d k) :=
    mem_union_right _ (mem_image_of_mem _ (atStart w.pos))
  have G : Guard M (face M (M.flip d)) := fun j v l r =>
    (guard j v l r).imp (fun i => i.trans t) (fun i => i.trans t)
  have r := lossless g (w.arc u) (Disk.Output.otherFace u w.outer) hex
    (by rw [w.count];exact a) (w.interval u) m G
  rwa [w.count] at r

variable (X : Output M (M.flip d) (block M d k) p k)
include w in
theorem end_eq : X.frame.y=((face M)^k) d := by
  have z := X.frame.stretch.across
  change face M (M.flip X.frame.base)=X.frame.y at z
  have q := w.before X.frame.cut.localData X.frame.first X.frame.pred
  rw [q,rev,X.frame.cut.localData.inv,←mul_apply,←pow_succ',show k-1+1=k by have:=w.pos;omega] at z
  exact z.symm
include w in
theorem passes (a : 3 ≤ k) (b : k≤5) (guard : Guard M d) : Guard X.K.small X.nextD := by
  have u := X.frame.cut.localData
  have t : M.turn.SameCycle d (face M (M.flip d)) := by
    rw [face,mul_apply,u.inv];exact step _ _
  have m : face M (M.flip d) ∈ vertices M (block M d k) :=
    mem_union_right _ (mem_image_of_mem _ (atStart w.pos))
  exact X.passGuard a b m (fun j v l r => (guard j v l r).imp (fun i => i.trans t) (fun i => i.trans t))
end Slot
end AddHex
end

section
/- Behind -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)

noncomputable def behind (j : ℕ) := ((face X.K.small)^j) (face X.K.small X.nextD)
theorem behindOut (j : ℕ) : X.behind j ∈ outside X.K.small :=
  orb.mpr (sameCycle_pow_right.mpr (orb.mp ((out_step _).mpr X.nextRim)))
theorem walkTail (j : ℕ) :
    X.K.old (X.behind j)=(advance M A)^[j] X.frame.y := by
  have b := X.frame.stretch.short
  rw [X.frame.len] at b
  induction j with
  | zero =>
    rw [behind,pow_zero,one_apply,nextD,←mul_apply,←pow_succ',
      show 5-k+1=6-k by omega,←X.frame.endMark,Function.iterate_zero_apply]
  | succ j ih =>
    unfold behind at *
    rw [pow_succ',mul_apply,advanceRule X.frame.cut,ih,Function.iterate_succ_apply']

theorem tailDeg (i : ℕ) (a : 0 < i) (b : i < (outside M).card-k) :
    degree X.K.small (X.behind i)=degree M (((face M)^i) X.frame.y) := by
  rw [labelRule X.frame.cut X.frame.line X.reroot (X.behindOut i),X.walkTail]
  cases i with
  | zero => omega
  | succ i => exact outsideLabel X.frame.stretch i (by rw [X.frame.len];exact b)
theorem tailSize (i : ℕ) (b : i < (outside M).card-k) :
    (orbit (face X.K.small) (X.K.small.flip (X.behind i))).card =
      (orbit (face M) (M.flip (((face M)^i) X.frame.y))).card := by
  have e := congrArg Finset.card (X.oldFace (X.behindOut i))
  rw [card_image_of_injective _ X.K.inj,X.walkTail,
    straight X.frame.stretch.outer i (by rw [X.frame.len];exact b)] at e
  exact e

theorem headDeg (a : 3 ≤ k) (b : k≤4) :
    degree X.K.small X.nextD=3 ∧ degree X.K.small (X.behind 0)=2 := by
  obtain ⟨s,e⟩ := admissible X a (by omega)
  rw [behind,pow_zero,one_apply,nextD,←e,←mul_apply,←pow_succ',show 5-k+1=6-k by omega]
  exact ⟨s.mid _ (by omega) (by omega),s.ends.2⟩
end Disk.Output
end

section
/- Run -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

def six (M : MapData) (d : D M) := (orbit (face M) (M.flip d)).card=6
def along (M : MapData) (d : D M) (j : ℕ) := ((face M)^j) d

/-- Slots following the first one, relative to its right endpoint. -/
def Runs (M : MapData) (v : ℕ → D M) : ℕ → List ℕ → Prop
| _, [] => True
| j, t::ts => (t=2 ∨ t=3) ∧ six M (v j) ∧ degree M (v (j+t))=3 ∧
   (∀ i, j < i → i < j+t → degree M (v i)=2) ∧ Runs M v (j+t) ts

structure Line (M : MapData) (d : D M) (k : ℕ) (ts : List ℕ) : Prop where
  lo : 3 ≤ k
  hi : k≤4
  room : k+ts.sum < (outside M).card
  slot : Slot M d k
  size : six M d
  tail : Runs M (along M (along M d k)) 0 ts

variable {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem transfer {j : ℕ} {ts : List ℕ} (h : Runs M (along M X.frame.y) j ts)
    (l : j+ts.sum < (outside M).card-k) : Runs X.K.small X.behind j ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons t ts ih =>
    rw [List.sum_cons] at l
    obtain ⟨e,g,u,v,w⟩ := h
    refine ⟨e,?_,?_,?_,ih w (by omega)⟩
    · unfold six;rw [X.tailSize _ (by omega)];exact g
    · rw [X.tailDeg _ (by omega) (by omega)];exact u
    · intro i a b;rw [X.tailDeg _ (by omega) (by omega)];exact v i a b

theorem runsShift {v z : ℕ → D M} {j r : ℕ} {ts : List ℕ}
    (e : ∀ i, z i=v (r+i)) (h : Runs M v (r+j) ts) : Runs M z j ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b,c,d,g⟩ := h
    refine ⟨a,by rwa [e],by rwa [e,←Nat.add_assoc],?_,ih ?_⟩
    · intro i l u;rw [e];exact d _ (by omega) (by omega)
    · rwa [←Nat.add_assoc]
end AddHex
end

section
/- Shift -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

variable {d : D M} {t : ℕ} {ts : List ℕ}
theorem shiftLine (r : Line M d k (t::ts))
    (X : Output M (M.flip d) (Slot.block M d k) p k) :
    Line X.K.small X.nextD (t+1) ts := by
  have v := r.tail
  unfold along at v
  rw [←r.slot.end_eq X] at v
  have a := r.lo
  have b := r.hi
  have len := r.room
  rw [List.sum_cons] at len
  obtain ⟨e,_,u,w,h⟩ := transfer X (j:=0) (ts:=t::ts) v (by rw [List.sum_cons];omega)
  have eq (j : ℕ) : ((face X.K.small)^(j+1)) X.nextD=X.behind j := by
    rw [pow_succ,mul_apply];rfl
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · have g := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at g
    omega
  · refine ⟨X.nextRim,by omega,(X.headDeg a b).1,?_,?_⟩
    · rw [eq];simpa using u
    · intro j l m
      cases j with
      | zero => omega
      | succ j =>
        rw [eq]
        by_cases n : j=0
        · rw [n];exact (X.headDeg a b).2
        exact w _ (by omega) (by omega)
  · have y := congrArg Finset.card (X.nextFace a (by omega))
    rw [card_image_of_injective _ X.K.inj] at y
    have q := r.tail
    obtain ⟨_,g,_⟩ := q
    rw [r.slot.end_eq X] at y
    exact y.trans g
  · rw [Nat.zero_add] at h
    apply runsShift (v:=X.behind) (r:=t)
    · intro i
      unfold along
      rw [eq,Disk.Output.behind,Disk.Output.behind,←mul_apply,←pow_add,Nat.add_comm i]
    · simpa using h
end AddHex
end

section
/- Peeling -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

/-- Actual successive outputs. Original tail slots use one exposed
edge more at the moment of removal. No existence premises in Line. -/
inductive Peels (p : ℕ) : {M : MapData} → D M → ℕ → List ℕ → MapData → Prop
| last {M : MapData} {d : D M} {k : ℕ}
    (X : Output M (M.flip d) (Slot.block M d k) p k) : Peels p d k [] X.K.small
| next {M N : MapData} {d : D M} {k t : ℕ} {ts : List ℕ}
    (X : Output M (M.flip d) (Slot.block M d k) p k)
    (tail : Peels p X.nextD (t+1) ts N) : Peels p d k (t::ts) N

theorem peelLine {d : D M} {ts : List ℕ} (h : Proper p M)
    (r : Line M d k ts) (g : Guard M d) :
    ∃ N, Peels p d k ts N ∧ Proper p N ∧ (Hit M → Hit N) ∧
      N.size+2*(k+ts.sum+ts.length)=M.size := by
  induction ts generalizing M d k with
  | nil =>
    obtain ⟨X⟩ := r.slot.cut h r.lo g r.size
    exact ⟨_,.last X,X.proper,X.rim,by simpa using X.size⟩
  | cons t ts ih =>
    obtain ⟨X⟩ := r.slot.cut h r.lo g r.size
    obtain ⟨N,u,v,w,z⟩ := ih X.proper (shiftLine r X) (r.slot.passes X r.lo (by have:=r.hi;omega) g)
    refine ⟨N,.next X u,v,fun a => w (X.rim a),?_⟩
    have l := X.size
    rw [List.sum_cons,List.length_cons]
    omega

theorem cleanPeel {d : D M} {ts : List ℕ} (h : Proper p M)
    (r : Line M d k ts) (g : ∀ x ∈ outside M, degree M x=3 → degree M (face M x)≠3) :
    ∃ N, Peels p d k ts N ∧ Proper p N ∧ (Hit M → Hit N) ∧
      N.size+2*(k+ts.sum+ts.length)=M.size :=
  peelLine h r (fun x u e j => (g x u e j).elim)
end AddHex
end

section
/- Transport -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

variable {N : MapData} {d : D M} {e : D N}

theorem rootPoint (w : Slot M d k) (X : Output M (M.flip d) (Slot.block M d k) p k) :
    M.flip (X.frame.point (k-1))=d := by
  have a := w.pos
  have g : face M (X.frame.point (k-1))=X.K.old X.frame.mark := by
    rw [←X.frame.run.2,Frame.point,Frame.point,←mul_apply,←pow_succ',
      show k-1+1=k by omega]
  have m : face M (X.frame.point (k-1)) ∉ Slot.block M d k := by
    rw [g]; exact fun v => safe X.frame.cut.toBare _ (.inl v)
  rw [w.after X.frame.cut.localData (X.frame.run.1 _ (by omega)) m,X.frame.cut.localData.inv]

theorem oneLift (u : Slot M d k) (v : Slot N e k)
    (X : Output M (M.flip d) (Slot.block M d k) p k)
    (Y : Output N (N.flip e) (Slot.block N e k) p k)
    (m : SameMarked X.K.small Y.K.small X.frame.mark Y.frame.mark) : SameMarked M N d e := by
  obtain ⟨E,i,r,g⟩ := m
  have a := u.pos
  have t := X.frame.back Y.frame E (i:=k-1) (by omega)
  rw [rootPoint u X,rootPoint v Y] at t
  exact ⟨_,X.frame.liftFlip Y.frame E i,X.frame.liftTurn Y.frame E i r g,t⟩

theorem pullMark (n : ℕ) (h : SameMarked M N (((face M)^n) d) (((face N)^n) e)) :
    SameMarked M N d e := by
  obtain ⟨E,i,r,g⟩ := h
  have v (j : ℕ) : E (((face M)^j) d)=((face N)^j) (E d) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,←ih]
      exact (r _).trans (congrArg N.turn (i _))
  rw [v] at g
  exact ⟨E,i,r,((face N)^n).injective g⟩
end AddHex
end

section
/- Inject -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

/-- Only the mark of the very last removal is retained. -/
inductive Records (p : ℕ) : {M : MapData} → D M → ℕ → List ℕ → {N : MapData} → D N → Prop
| last {M : MapData} {d : D M} {k : ℕ} (w : Slot M d k)
    (X : Output M (M.flip d) (Slot.block M d k) p k) : Records p d k [] X.frame.mark
| next {M N : MapData} {d : D M} {e : D N} {k t : ℕ} {ts : List ℕ}
    (w : Slot M d k) (X : Output M (M.flip d) (Slot.block M d k) p k)
    (tail : Records p X.nextD (t+1) ts e) : Records p d k (t::ts) e

variable {d : D M} {ts : List ℕ} {N : MapData} {v : D N}
theorem finalMark (r : Line M d k ts) (a : Peels p d k ts N) :
    ∃ v : D N, v ∈ outside N ∧ Records p d k ts v := by
  induction a with
  | last X => exact ⟨_,X.marked,.last r.slot X⟩
  | next X _ ih =>
    obtain ⟨y,g,l⟩ := ih (shiftLine r X)
    exact ⟨y,g,.next r.slot X l⟩

theorem reflectRow {M' N' : MapData} {d' : D M'} {v' : D N'}
    (a : Records p d k ts v) (b : Records p d' k ts v') (e : SameMarked N N' v v') :
    SameMarked M M' d d' := by
  induction a generalizing M' N' with
  | last w X =>
    cases b with
    | last w' Y => exact oneLift w w' X Y e
  | @next _ _ _ _ k t ts w X _ ih =>
    cases b with
    | next w' Y h =>
      exact oneLift w w' X Y (pullMark (5-k) (ih h e))

theorem markedPeel (h : Proper p M) (r : Line M d k ts) (g : Guard M d) :
    ∃ (N : MapData) (v : D N), v ∈ outside N ∧ Records p d k ts v ∧ Proper p N ∧
      (Hit M → Hit N) ∧ N.size + 2*(k+ts.sum+ts.length)=M.size ∧
      ∀ (M' N' : MapData) (d' : D M') (v' : D N'),
        Records p d' k ts v' → SameMarked N N' v v' → SameMarked M M' d d' := by
  obtain ⟨N,u,j,w,l⟩ := peelLine h r g
  obtain ⟨x,a,b⟩ := finalMark r u
  exact ⟨_,_,a,b,j,w,l,fun _ _ _ _ c e => reflectRow b c e⟩
end AddHex
end

section
/- Outer -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)

theorem backRun (j : ℕ) (l : j < k) :
    ((face s.big)^j) s.big.root=s.put (b ⟨k-1-j,by omega⟩) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply,ih (by omega),bstep,if_neg (by simp;omega)]
    exact congrArg (fun i => s.put (b i)) (Fin.ext (by simp [Nat.sub_sub,Nat.add_assoc]))

theorem outerSlot (h : Proper p M) : Slot s.big s.big.root k := by
  have a := s.lo
  refine ⟨memOrb _ _,by omega,s.degX h,?_,?_⟩
  · have r := s.backRun (k-1) (by omega)
    rw [show (face s.big)^k=(face s.big)^(k-1+1) by rw [Nat.sub_add_cancel (by omega)],
      pow_succ',mul_apply,r,bstep,if_pos (by simp),s.oldD h,if_pos (Or.inr SameCycle.rfl)]
  · intro j m l
    rw [s.backRun j l]
    exact (s.newD _ ⟨k-j,by omega⟩ (by simp;omega)).1

theorem full (h : Proper p M) : Slot.block s.big s.big.root k=s.A := by
  apply eq_of_subset_of_card_le _ (by rw [s.ac,(s.outerSlot h).count])
  intro u v
  obtain ⟨j,m,rfl⟩ := mem_image.mp v
  rw [Slot.rev,s.backRun j (mem_range.mp m),s.flip]
  exact s.ain _

theorem reset {N : MapData} {K : Keep N} {u v : D N} {B : Finset (D N)}
    (c : Cut N K u B) (e : (face N).SameCycle u v) : Cut N K v B := by
  obtain ⟨⟨l,a,i,m⟩,r⟩ := c
  have j := sameOrb e
  refine ⟨⟨l,?_,fun g => i (orb.mpr ((orb.mp g).trans e.symm)),m⟩,?_⟩
  · exact ⟨by rw [←j];exact a.sub,a.shared,a.left,a.right,a.stop⟩
  · rw [←j];exact r

theorem standard (h : Proper p M) :
    ∃ X : Output s.big (s.big.flip s.big.root) (Slot.block s.big s.big.root k) p k,
    X.K.small=M ∧ HEq X.frame.mark s.x := by
  have v : (face s.big).SameCycle s.f (s.big.flip s.big.root) := by
    change (face s.big).SameCycle s.f (s.big.flip (s.put (b s.last)))
    rw [s.flip];exact s.ainFace _
  rw [s.full h]
  have c := reset (s.cut h) v
  have t := s.trace h
  let T : Frame s.big s.keep (s.big.flip s.big.root) s.A k :=
    ⟨c,s.line,by rw [←sameOrb v];exact s.hex,s.ac,s.x,s.put (o s.y),
      ⟨t.short,t.room,v.symm,t.back,t.inner,t.front,t.across,t.outer⟩⟩
  refine ⟨⟨s.keep,T,s.baseProper h,(s.output h).marked,(s.output h).word,
    (s.output h).size,(s.output h).rim⟩,s.recovery,?_⟩
  exact HEq.rfl

end AddHex.Site
end

section
/- Snoc -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

variable {N : MapData} {d : D M} {v : D N} {ts : List ℕ} {j t : ℕ}

theorem recordsCast {P : MapData} {y : D P} (a : Records p d j ts v)
    (g : N=P) (m : HEq v y) : Records p d j ts y := by
  subst P
  rw [←eq_of_heq m];exact a

def lastK (j : ℕ) (ts : List ℕ) := ((ts.reverse.head?).map (·+1)).getD j

theorem lastK_cons (l : ℕ) : lastK j (l::ts)=lastK (l+1) ts := by
  unfold lastK;rw [List.reverse_cons]
  cases ts.reverse <;> rfl

theorem recordMore {z : D N} (a : Records p d j ts v)
    (pos : 0 < k) (w : Slot N z k) (Y : Output N (N.flip z) (Slot.block N z k) p k)
    (e : ((face N)^(5-lastK j ts)) v=z) :
    Records p d j (ts++[k-1]) Y.frame.mark := by
  induction a with
  | @last M d j u X =>
    change X.nextD=z at e
    subst z
    apply Records.next u X
    rw [Nat.sub_add_cancel pos]
    exact .last w Y
  | @next M N d v j l ts u X a ih =>
    rw [List.cons_append]
    rw [lastK_cons] at e
    exact .next u X (ih w Y e)

def Packed (p : ℕ) {M : MapData} (d : D M) (ks : List ℕ) {N : MapData} (v : D N) :=
  ∃ j ts, ks.reverse=j::ts ∧ Records p d j (ts.map (·-1)) v
theorem tailLast {ks : List ℕ} (a : 0 < t) (e : (t::ks).reverse=j::ts) :
    lastK j (ts.map (·-1))=t := by
  have v := congrArg List.reverse e
  rw [List.reverse_reverse,List.reverse_cons] at v
  unfold lastK
  rw [←List.map_reverse]
  cases t' : ts.reverse with
  | nil =>
    simp [t'] at v
    simp [v.1.symm]
  | cons x xs =>
    simp [t'] at v
    simp [←v.1,Nat.sub_add_cancel a]
end AddHex
end

section
/- Round -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

theorem roundTrip {N : MapData} {u : Track M n} {ks : List ℕ}
    (b : Builds p u (k::ks) N) (l : q+(6-k)=n) :
    ∃ d : D N, Packed p d (k::ks) (u.d q) := by
  induction ks generalizing k M n N q with
  | nil =>
    cases b with
    | @add _ _ r _ _ _ _ s f x h _ _ _ _ _ tail =>
      cases tail
      have z : r=q := by omega
      subst r
      obtain ⟨Y,E,H⟩ := s.standard h
      rw [x] at H
      exact ⟨s.big.root,k,[],rfl,recordsCast (Records.last (s.outerSlot h) Y) E H⟩
  | cons t ts ih =>
    cases b with
    | @add _ _ r _ _ _ _ s f x h _ _ _ _ _ tail =>
      have z : r=q := by omega
      subst r
      obtain ⟨Y,E,H⟩ := s.standard h
      rw [x] at H
      have len : 3 ≤ t ∧ t≤5 := by
        cases tail with
        | add _ v _ _ _ _ _ _ _ _ _ => exact ⟨v.lo,v.hi⟩
      have room : 6-t ≤ q+1 := by
        cases tail with
        | add _ _ l' _ _ _ _ _ _ _ _ => omega
      let r := q+1-(6-t)
      obtain ⟨d,j,L,e,g⟩ := ih tail (by dsimp [r];omega : r+(6-t)=q+1)
      have endAt : ((face s.big)^(5-lastK j (L.map (·-1)))) ((u.feed s f x).d r)=s.big.root := by
        rw [tailLast (by omega) e,(u.feed s f x).walk _ _ (by dsimp [r];omega),
          show r+(5-t)=q by dsimp [r];omega]
        simp [Track.feed,Track.follow];rfl
      have y := recordMore g (by have:=s.lo;omega) (s.outerSlot h) Y endAt
      refine ⟨d,j,L++[k],by rw [List.reverse_cons,e,List.cons_append],?_⟩
      rw [List.map_append,List.map_singleton]
      exact recordsCast y E H
end AddHex
end

section
/- Result -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}

theorem packedUnique {N M' N' : MapData} {ks : List ℕ}
    {x : D M} {y : D N} {x' : D M'} {y' : D N'}
    (r : Packed p x ks y) (s : Packed p x' ks y') (e : SameMarked N N' y y') :
    SameMarked M M' x x' := by
  obtain ⟨j,L,u,g⟩ := r
  obtain ⟨i,T,v,h⟩ := s
  rw [u] at v
  obtain ⟨rfl,rfl⟩ := List.cons.inj v
  exact reflectRow g h e

/-- From an exterior word alone, construct the marked preimage. The
uniqueness conclusion compares against arbitrary records of these lengths,
without assuming that they were produced by this insertion algorithm. -/
theorem inverseRow {x : D M} (h : Proper p M) (d : x ∈ outside M)
    (length : n < (outside M).card) (a : 3 ≤ k) (b : k ≤ 5)
    (l : q+(6-k)=n)
    (w : (path d length).block q) {ks : List ℕ} (v : Fits (path d length).deg q ks) :
    ∃ (N : MapData) (y : D N), Proper p N ∧ N.size=M.size+2*(k::ks).sum ∧
      Packed p y (k::ks) (((face M)^q) x) ∧
      ∀ (N' M' : MapData) (y' : D N') (z : D M'),
        Packed p y' (k::ks) z → SameMarked M M' (((face M)^q) x) z → SameMarked N N' y y' := by
  obtain ⟨N,B,g,C⟩ := buildRow h _ a b l w v
  obtain ⟨y,r⟩ := roundTrip B l
  exact ⟨N,y,g,C,r,fun _ _ _ _ u e => packedUnique r u e⟩
end AddHex
end

/- Marked row equivalence. AI-assisted research by OpenAI Codex, 2026-12-18.
The official unmarked classification is still open in this development. -/

section
/- Period -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

theorem lap (a : d ∈ outside M) : along M d (outside M).card=d := by
  let L := (outside M).card
  have pos : 0 < L := card_pos.mpr ⟨d,a⟩
  have v : (range L).image (along M d) ⊆ outside M := by
    intro y b; obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact orb.mpr (sameCycle_pow_right.mpr (orb.mp a))
  have t := eq_of_subset_of_card_le v (by
    rw [card_image_iff.mpr (by
      intro i hi j hj e
      exact le_antisymm (le_of_not_gt fun g => powersDistinct a (mem_range.mp hi) g e.symm)
        (le_of_not_gt fun g => powersDistinct a (mem_range.mp hj) g e)),card_range])
  have h : along M d L ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp a))
  rw [←t] at h
  obtain ⟨i,b,e⟩ := mem_image.mp h
  have j := mem_range.mp b
  cases i with
  | zero => exact e.symm
  | succ i =>
    unfold along at e
    rw [show (face M)^L=(face M)^(L-1+1) by rw [Nat.sub_add_cancel pos],
      pow_succ',pow_succ',mul_apply,mul_apply] at e
    exact (powersDistinct a (show L-1 < L by omega) (by omega : i < L-1)
      ((face M).injective e)).elim
end AddHex

end

section
/- Prefix -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def levels (M : MapData) (x : D M) (i : ℕ) := degree M (along M x i)
theorem chain (x : D M) (i j : ℕ) :
    along M (along M x i) j=along M x (i+j) := by
  unfold along;rw [←mul_apply,←pow_add,Nat.add_comm]

variable (X : Output M (M.flip d) (Slot.block M d k) p k)
noncomputable def leftEnd (q : ℕ) := X.behind ((outside M).card-k-q)
theorem leftOut (q : ℕ) : leftEnd X q ∈ outside X.K.small := X.behindOut _

theorem toMark (l : q+k < (outside M).card) :
    along X.K.small (leftEnd X q) q=X.frame.mark := by
  have b := X.frame.stretch.short
  rw [X.frame.len] at b
  have f := perimeter X.frame.cut X.frame.line X.reroot
  rw [X.frame.hex,X.frame.len] at f
  unfold leftEnd Disk.Output.behind Disk.Output.nextD along
  rw [←mul_apply,←pow_add,←mul_apply,←pow_succ,←mul_apply,←pow_add,
    show q+((outside M).card-k-q)+1+(5-k)=(outside X.K.small).card by omega]
  exact lap X.marked

theorem prefixEq (s : Slot M d k) (a : x ∈ outside M) (e : along M x q=d)
    (l : q+k < (outside M).card) (i : ℕ) (m : i < q) :
    levels X.K.small (leftEnd X q) i=levels M x i := by
  let j := (outside M).card-k-q
  have z : along X.K.small (leftEnd X q) i=X.behind (j+i) := by
    exact chain (face X.K.small X.nextD) j i
  unfold levels
  rw [z,X.tailDeg _ (by dsimp [j];omega) (by dsimp [j];omega),s.end_eq X]
  change degree M (along M (along M d k) (j+i))=_
  rw [←e,chain,chain,show q+(k+(j+i))=(outside M).card+i by dsimp [j];omega,←chain,lap a]

theorem markEq (l : q+k < (outside M).card) (i : ℕ) :
    along X.K.small (leftEnd X q) (q+i) = along X.K.small X.frame.mark i := by
  rw [←chain,toMark X l]
end AddHex

end

section
/- Profile -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def Profile (M : MapData) (v : D M) (codes : List ℕ) : Prop :=
  ∃ (k : ℕ) (ks : List ℕ) (q : ℕ) (x : D M) (a : x ∈ outside M)
    (l : q+(6-k)<(outside M).card),
    codes=k::ks ∧ 3 ≤ k ∧ k≤4 ∧ along M x q=v ∧
    (path a l).block q ∧ Fits (levels M x) q ks

variable (X : Output M (M.flip d) (Slot.block M d k) p k)
theorem fitNext (r : Line M d k ts) (a : x ∈ outside M) (e : along M x q=d)
    (l : q+k+ts.sum < (outside M).card) (v : Fits (levels M x) q ks) :
    Fits (levels X.K.small (leftEnd X q)) (q+(5-k)) (k::ks) := by
  obtain ⟨s,g⟩ := admissible X r.lo (by have:=r.hi;omega)
  refine ⟨r.lo,r.hi,q,rfl,?_,?_,fits_transport v (prefixEq X r.slot a e (by omega))⟩
  · rw [levels,toMark X (by omega),←g];exact s.ends.1
  · intro i u j
    rw [levels,show i=q+(i-q) by omega,markEq X (by omega),←g]
    exact s.mid _ (by omega) (by omega)

theorem endBlock (r : Line M d k ts) (l : q+k < (outside M).card)
    (b : q+(6-k)<(outside X.K.small).card) :
    (path (leftOut X q) b).block q := by
  obtain ⟨s,g⟩ := admissible X r.lo (by have:=r.hi;omega)
  change levels X.K.small (leftEnd X q) q=2 ∧
    levels X.K.small (leftEnd X q) (q+(6-k))=2 ∧
    ∀ i, q < i → i < q+(6-k) → levels X.K.small (leftEnd X q) i=3
  refine ⟨?_,?_,?_⟩
  · rw [levels,toMark X l,←g];exact s.ends.1
  · rw [levels,markEq X l,←g];exact s.ends.2
  · intro i u j
    rw [levels,show i=q+(i-q) by omega,markEq X l,←g]
    exact s.mid _ (by omega) (by omega)
end AddHex

end

section
/- Out -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

theorem afterRow {z : D N} (u : Records p d k ts z) (r : Line M d k ts)
    (a : x ∈ outside M) (e : along M x q=d)
    (l : q+k+ts.sum < (outside M).card) (v : Fits (levels M x) q ks) :
    Profile N z ((ts.map (·+1)).reverse ++ k::ks) := by
  induction u generalizing q ks with
  | @last M d k w X =>
    have b := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.hex,X.frame.len] at b
    have h := r.hi
    have j : q+k < (outside M).card := by simpa using l
    have f : q+(6-k)<(outside X.K.small).card := by omega
    exact ⟨k,ks,q,leftEnd X q,leftOut X q,f,rfl,r.lo,r.hi,toMark X j,endBlock X r j f,
      fits_transport v (prefixEq X w a e j)⟩
  | @next M N d z k t ts w X _ ih =>
    have b := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.hex,X.frame.len] at b
    have h := r.hi
    rw [List.sum_cons] at l
    have j : q+k < (outside M).card := by omega
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (shiftLine r X) (leftOut X q) (markEq X j (5-k)) (by omega)
      (fitNext X r a e (by rw [List.sum_cons];omega) v)
end AddHex

end

section
/- Undo -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

variable (X : Output M (M.flip d) (Slot.block M d k) p k)
theorem takeBack {v : ℕ → D X.K.small} {t j : ℕ}
    (e : ∀ i, v i=X.behind (t+i))
    (h : Runs X.K.small v j ts) (b : t+j+ts.sum < (outside M).card-k) :
    Runs M (along M X.frame.y) (t+j) ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons u us ih =>
    rw [List.sum_cons] at b
    obtain ⟨r,f,l,m,w⟩ := h
    refine ⟨r,?_,?_,?_,?_⟩
    · unfold six at *
      rw [e,X.tailSize _ (by omega)] at f
      exact f
    · rw [e,X.tailDeg _ (by omega) (by omega),←Nat.add_assoc] at l
      exact l
    · intro i a c
      have z := m (i-t) (by omega) (by omega)
      rw [e,show t+(i-t)=i by omega,X.tailDeg _ (by omega) (by omega)] at z
      exact z
    · rw [Nat.add_assoc];exact ih w (by omega)

theorem unshift {t : ℕ} (a : 3 ≤ k) (b : k≤4) (w : Slot M d k)
    (l : k+(t::ts).sum < (outside M).card)
    (r : Line X.K.small X.nextD (t+1) ts) : Line M d k (t::ts) := by
  have g := r.lo
  have h := r.hi
  refine ⟨a,b,l,w,X.frame.hex,?_⟩
  rw [List.sum_cons] at l
  change Runs M (along M (((face M)^k) d)) 0 (t::ts)
  rw [←w.end_eq X]
  have eq (j : ℕ) : ((face X.K.small)^(j+1)) X.nextD=X.behind j := by rw [pow_succ,mul_apply];rfl
  refine ⟨by omega,?_,?_,?_,?_⟩
  · have z := congrArg Finset.card (X.nextFace a (by omega))
    rw [card_image_of_injective _ X.K.inj] at z
    exact z.symm.trans r.size
  · have z := r.slot.right
    rw [eq,X.tailDeg _ (by omega) (by omega)] at z
    rw [Nat.zero_add];exact z
  · intro i m n
    have z := r.slot.mid (i+1) (by omega) (by omega)
    rw [eq,X.tailDeg _ m (by omega)] at z
    exact z
  · rw [Nat.zero_add,←Nat.add_zero t]
    apply takeBack X _ r.tail (by omega)
    intro i
    unfold along
    rw [eq,Disk.Output.behind,Disk.Output.behind,←mul_apply,←pow_add,Nat.add_comm i]
end AddHex

end

section
/- Extent -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def codes (k : ℕ) (ts : List ℕ) := (ts.map (·+1)).reverse ++ [k]
def Width (ks : List ℕ) := (ks.map (fun i => 5-i)).sum
def legal (k : ℕ) (ts : List ℕ) := 3 ≤ k ∧ k≤4 ∧ ∀ t ∈ ts, t=2 ∨ t=3
theorem width_eq {w : ℕ → ℕ} (h : Fits w q ks) : Width ks=q := by
  induction ks generalizing q with
  | nil => exact (show q=0 from h).symm
  | cons t ts ih =>
    obtain ⟨_,_,r,g,_,_,u⟩ := h
    simp only [Width,List.map_cons,List.sum_cons]
    change 5-t+Width ts=q
    rw [ih u];omega
theorem profileRoom {z : D N} (h : Profile N z ks) : Width ks+1 < (outside N).card := by
  obtain ⟨j,L,r,y,_,l,rfl,_,b,_,_,u⟩ := h
  change 5-j+Width L+1 < _
  rw [width_eq u];omega

theorem widthStep (t : ℕ) :
    Width (codes k (t::ts))=Width (codes (t+1) ts)+(5-k) := by
  simp [codes,Width,Nat.add_assoc]

variable {z : D N}
theorem perimeterRow (r : Records p d k ts z) (l : legal k ts) :
    (outside N).card+k+ts.sum=(outside M).card+Width (codes k ts)+1 := by
  induction r with
  | last w X =>
    have e := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at e
    have a := l.2.1
    simp [codes,Width];omega
  | @next M N d z k t ts w X u ih =>
    have e := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at e
    have a := l.2.1
    have b := l.2.2 t (by simp)
    have q := ih ⟨by omega,by omega,fun i j => l.2.2 i (List.mem_cons_of_mem _ j)⟩
    rw [widthStep,List.sum_cons];omega

theorem recognize (r : Records p d k ts z) (l : legal k ts)
    (room : k+ts.sum < (outside M).card) : Line M d k ts := by
  induction r with
  | last w X => exact ⟨l.1,l.2.1,room,w,X.frame.hex,trivial⟩
  | @next M N d z k t ts w X u ih =>
    have e := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at e
    have a := l.2.1
    have b := l.2.2 t (by simp)
    rw [List.sum_cons] at room
    exact unshift X l.1 a w (by rw [List.sum_cons];omega)
      (ih ⟨by omega,by omega,fun i j => l.2.2 i (List.mem_cons_of_mem _ j)⟩ (by omega))
end AddHex

end

section
/- Descent -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

variable {e : D N} (E : D M ≃ D N) (a : ∀ u, E (M.flip u)=N.flip (E u))
    (b : ∀ u, E (M.turn u)=N.turn (E u))
include a b in
theorem walkIso (d : D M) (i : ℕ) : E (along M d i)=along N (E d) i := by
  unfold along
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,←ih]
    exact (b _).trans (congrArg N.turn (a _))

theorem markOld (s : Slot M d k)
    (X : Output M (M.flip d) (Slot.block M d k) p k) :
    X.K.old X.frame.mark=face M (M.flip d) := by
  have l := s.pos
  have g := congrArg M.flip (rootPoint s X)
  rw [X.frame.cut.localData.inv] at g
  refine Eq.trans ?_ (congrArg (face M) g)
  rw [←X.frame.run.2,Frame.point,Frame.point,←mul_apply,←pow_succ',
    show k-1+1=k by omega]

theorem jumpOld (K : Keep M) (d : D K.small) :
    Trace.Jump M.turn K.S (K.old d) (K.old (K.small.turn d)) := by
  unfold Keep.old;rw [K.turn];exact Trace.cut_spec _ _ _

theorem descend (s : Slot M d k) (t : Slot N e k)
    (X : Output M (M.flip d) (Slot.block M d k) p k)
    (Y : Output N (N.flip e) (Slot.block N e k) p k)
    (h : SameMarked M N d e) : SameMarked X.K.small Y.K.small X.frame.mark Y.frame.mark := by
  obtain ⟨f,j,r,g⟩ := h
  have B (u : D M) : f u ∈ Slot.block N e k ↔ u ∈ Slot.block M d k := by
    have w (i : ℕ) : Slot.rev N e i=f (Slot.rev M d i) := by
      rw [←g];exact ((j _).trans (congrArg N.flip (walkIso f j r d i))).symm
    simp only [Slot.block,mem_image,w,Equiv.apply_eq_iff_eq]
  have C (u : D M) : Y.K.S (f u) ↔ X.K.S u := by
    rw [X.frame.cut.keep,Y.frame.cut.keep,ErasedDart,ErasedDart,←j,B,B]
  let U : D X.K.small ≃ D Y.K.small :=
    X.K.e.symm.trans ((f.subtypeEquiv (fun i => (C i).symm)).trans Y.K.e)
  have H (u : D X.K.small) : Y.K.old (U u)=f (X.K.old u) := by
    exact congrArg Subtype.val (Y.K.e.symm_apply_apply (⟨f (X.K.old u),(C _).mpr (X.K.e.symm u).property⟩ : Subtype Y.K.S))
  refine ⟨U,?_,?_,?_⟩
  · intro u;apply Y.K.inj;rw [H,X.K.flip,j,Y.K.flip,H]
  · intro u
    apply Y.K.inj
    rw [H]
    have l := (jumpOld X.K u).map f r C
    rw [←H] at l
    exact l.unique (jumpOld Y.K _)
  · apply Y.K.inj
    rw [H,markOld s X,markOld t Y,←g]
    exact (r _).trans (congrArg N.turn ((j _).trans (congrArg N.flip (j _))))
end AddHex

end

section
/- Bridge -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

variable {z : D N}
theorem isoRow {P Q : MapData} {e : D P} {v : D Q}
    (r : Records p d k ts z) (s : Records p e k ts v) :
    SameMarked M P d e ↔ SameMarked N Q z v := by
  refine ⟨?_,reflectRow r s⟩
  intro h
  induction r generalizing P Q with
  | last w X =>
    cases s with
    | last w' Y => exact descend w w' X Y h
  | @next _ _ _ _ k _ _ w X _ ih =>
    cases s with
    | next w' Y t =>
      obtain ⟨f,j,b,g⟩ := descend w w' X Y h
      exact ih t ⟨f,j,b,(walkIso f j b X.frame.mark (5-k)).trans
        (congrArg (fun v => along Y.K.small v (5-k)) g)⟩

theorem unpack (r : Packed p d (codes k ts) z) : Records p d k ts z := by
  obtain ⟨j,u,e,h⟩ := r
  simp [codes] at e
  obtain ⟨rfl,rfl⟩ := e
  simpa [List.map_map,Function.comp_def] using h

theorem fromProfile (l : legal k ts) (h : Proper p N) (g : Profile N z (codes k ts)) :
    ∃ (M : MapData) (d : D M), Proper p M ∧ Line M d k ts ∧ Records p d k ts z := by
  have b := profileRoom g
  obtain ⟨j,L,r,y,a,m,e,u,v,w,f,t⟩ := g
  obtain ⟨M,d,i,_,R,_⟩ := inverseRow h a m u (by omega) rfl f (ks:=L) t
  rw [←e] at R
  have A := unpack R
  change Records p d k ts (along N y r) at A
  rw [w] at A
  have E := perimeterRow A l
  exact ⟨M,d,i,recognize A l (by omega),A⟩

theorem toProfile (h : Proper p M) (r : Line M d k ts) (g : Guard M d) :
    ∃ (N : MapData) (z : D N), Proper p N ∧ Profile N z (codes k ts) ∧ Records p d k ts z := by
  obtain ⟨N,z,_,u,v,_⟩ := markedPeel h r g
  exact ⟨N,z,v,afterRow u r r.slot.outer (q:=0) (ks:=[]) rfl
    (by simpa using r.room) rfl,u⟩
end AddHex

end

section
/- Tail -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

variable {z : D N}
theorem sameRest (r : Records p d k ts z) (u : Line M d k ts) (i : ℕ)
    (a : 0 < i) (b : k+ts.sum+i < (outside M).card) :
    levels N z (6-lastK k ts+i)=levels M d (k+ts.sum+i) := by
  induction r with
  | @last M d k w X =>
    have j := u.hi
    have e : X.behind i = along X.K.small X.frame.mark (6-k+i) := by
      have g : face X.K.small X.nextD=along X.K.small X.frame.mark (6-k) := by
        rw [Disk.Output.nextD,along,←mul_apply,←pow_succ',show 5-k+1=6-k by omega]
      change along _ (face _ _) i=_
      rw [g,chain]
    change levels _ _ (6-k+i)=_
    unfold levels
    rw [←e,X.tailDeg i a (by omega),w.end_eq X,List.sum_nil,Nat.add_zero,←chain]
    rfl
  | @next M N d z k t ts w X _ ih =>
    have j := u.hi
    have c := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at c
    rw [List.sum_cons] at b
    rw [lastK_cons,ih (shiftLine u X) (by omega),List.sum_cons]
    have g : along X.K.small X.nextD (t+1+ts.sum+i)=X.behind (t+ts.sum+i) := by
      rw [show t+1+ts.sum+i=t+ts.sum+i+1 by omega,along,pow_succ,mul_apply];rfl
    unfold levels
    rw [g,X.tailDeg _ (by omega) (by omega),w.end_eq X,
      show k+(t+ts.sum)+i=k+(t+ts.sum+i) by omega,←chain]
    rfl
end AddHex

end

section
/- Clean -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def HexSafe (m : ℕ) (w : ℕ → ℕ) :=
  ∀ i, i < m → (0 < i ∧ w i=2) ∨ (i+1 < m ∧ w (i+1)=2)
def Rest (M : MapData) (d : D M) (j m : ℕ) (w : ℕ → ℕ) :=
  ∀ i, 0 < i → i < m → levels M d (j+i)=w i

theorem safeRuns {v : ℕ → D M} {j : ℕ} (h : Runs M v j ts) (i : ℕ)
    (a : j ≤ i) (b : i < j+ts.sum) :
    degree M (v i)=2 ∨ degree M (v (i+1))=2 := by
  induction ts generalizing j with
  | nil => simp at b;omega
  | cons t ts ih =>
    obtain ⟨l,_,_,mid,u⟩ := h
    rw [List.sum_cons] at b
    by_cases m : i < j+t
    · by_cases r : i=j
      · exact .inr (mid _ (by omega) (by omega))
      exact .inl (mid _ (by omega) m)
    exact ih u (by omega) (by omega)

theorem cleanInside (u : Line M d k ts) (i : ℕ) (b : i < k+ts.sum) :
    levels M d i=2 ∨ levels M d (i+1)=2 := by
  have g := u.lo
  by_cases l : i < k
  · by_cases z : i=0
    · exact .inr (u.slot.mid _ (by omega) (by omega))
    exact .inl (u.slot.mid i (by omega) l)
  have t := safeRuns u.tail (i-k) (by omega) (by omega)
  rw [chain,chain,show k+(i-k)=i by omega,show k+(i-k+1)=i+1 by omega] at t
  exact t

theorem safeGuard {m : ℕ} {w : ℕ → ℕ} (s : HexSafe m w) (u : Line M d k ts)
    (l : (outside M).card=k+ts.sum+m) (r : Rest M d (k+ts.sum) m w) : Guard M d := by
  intro y h a b
  obtain ⟨j,e⟩ := ((orb.mp u.slot.outer).symm.trans (orb.mp h)).exists_nat_pow_eq
  have ex : ∃ j : ℕ, along M d j=y := ⟨j,e⟩
  let i := Nat.find ex
  have g : along M d i=y := Nat.find_spec ex
  have f : i < (outside M).card := by
    by_contra v
    have p := u.room
    have t : along M d (i-(outside M).card)=y := by
      rw [←lap u.slot.outer,chain,Nat.add_sub_of_le (by omega)]
      exact g
    exact Nat.find_min ex (by change i-(outside M).card < i;omega) t
  have z : levels M d i=2 ∨ levels M d (i+1)=2 := by
    by_cases c : i < k+ts.sum
    · exact cleanInside u i c
    rcases s (i-(k+ts.sum)) (by omega) with ⟨v,t⟩|⟨v,t⟩
    · left;have q := (r _ v (by omega)).trans t
      rwa [Nat.add_sub_of_le (by omega)] at q
    · right;have q := (r _ (by omega) v).trans t
      rwa [←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at q
  have v : along M d (i+1)=face M y := by rw [←g,along,along,pow_succ',mul_apply]
  unfold levels at z
  rw [v,g,a,b] at z
  simp at z
end AddHex

end

section
/- Side -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

structure Mark where
  map : MapData
  dart : D map

variable (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ)
def HexLarge (x : Mark) :=
  Proper p x.map ∧ Line x.map x.dart k ts ∧
  (outside x.map).card=k+ts.sum+m ∧ Rest x.map x.dart (k+ts.sum) m w
def HexSmall (x : Mark) :=
  Proper p x.map ∧ Profile x.map x.dart (codes k ts) ∧
  (outside x.map).card=Width (codes k ts)+1+m ∧ Rest x.map x.dart (6-lastK k ts) m w
variable {p k ts m w}
theorem down (l : legal k ts) (s : HexSafe m w) {x : Mark} (a : HexLarge p k ts m w x) :
    ∃ y : Mark, HexSmall p k ts m w y ∧ Records p x.dart k ts y.dart := by
  obtain ⟨h,r,c,u⟩ := a
  obtain ⟨N,z,g,f,t⟩ := toProfile h r (safeGuard s r c u)
  have b := perimeterRow t l
  refine ⟨⟨N,z⟩,⟨g,f,?_,?_⟩,t⟩
  · change (outside N).card=_;omega
  · intro i j v
    exact (sameRest t r i j (by omega)).trans (u i j v)
theorem up (l : legal k ts) {y : Mark} (a : HexSmall p k ts m w y) :
    ∃ x : Mark, HexLarge p k ts m w x ∧ Records p x.dart k ts y.dart := by
  obtain ⟨h,f,c,u⟩ := a
  obtain ⟨M,d,g,r,t⟩ := fromProfile l h f
  have b := perimeterRow t l
  refine ⟨⟨M,d⟩,⟨g,r,?_,?_⟩,t⟩
  · change (outside M).card=_;omega
  · intro i j v
    exact (sameRest t r i j (by omega)).symm.trans (u i j v)
end AddHex

end

section
/- Equivalence -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def rel (P : Mark → Prop) (x y : Subtype P) :=
  SameMarked x.val.map y.val.map x.val.dart y.val.dart
def MarkedClasses (P : Mark → Prop) := Quot (rel P)
theorem sameSelf (a : Mark) : SameMarked a.map a.map a.dart a.dart :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,rfl⟩

noncomputable def rowEquiv {m : ℕ} {w : ℕ → ℕ} (p : ℕ) (l : legal k ts) (s : HexSafe m w) :
    MarkedClasses (HexLarge p k ts m w) ≃ MarkedClasses (HexSmall p k ts m w) := by
  let A := HexLarge p k ts m w
  let B := HexSmall p k ts m w
  have f (x : Subtype A) : ∃ y : Subtype B, Records p x.val.dart k ts y.val.dart := by
    obtain ⟨y,a,b⟩ := down l s x.property
    exact ⟨⟨y,a⟩,b⟩
  have g (y : Subtype B) : ∃ x : Subtype A, Records p x.val.dart k ts y.val.dart := by
    obtain ⟨x,a,b⟩ := up l y.property
    exact ⟨⟨x,a⟩,b⟩
  let F (x : Subtype A) := (f x).choose
  let G (y : Subtype B) := (g y).choose
  have h (x : Subtype A) : Records p x.val.dart k ts (F x).val.dart := (f x).choose_spec
  have j (y : Subtype B) : Records p (G y).val.dart k ts y.val.dart := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk (rel B) (F x)) (fun x y e =>
    Quot.sound ((isoRow (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk (rel A) (G y)) (fun x y e =>
    Quot.sound ((isoRow (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=rel A) (a:=G (F u)) (b:=u)
      ((isoRow (j (F u)) (h u)).mpr (sameSelf (F u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=rel B) (a:=F (G u)) (b:=u)
      ((isoRow (h (G u)) (j u)).mp (sameSelf (G u).val))
end AddHex

end

section
/- Read -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def readAt (w : ℕ → ℕ) (j n : ℕ) := (List.range n).map (fun i => w (j+i))
theorem splitRead (w : ℕ → ℕ) (j a b : ℕ) :
    readAt w j (a+b)=readAt w j a ++ readAt w (j+a) b := by
  simp [readAt,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]
theorem equalRead {u v : ℕ → ℕ} {i j : ℕ}
    (h : ∀ r < n, u (i+r)=v (j+r)) : readAt u i n=readAt v j n :=
  List.map_congr_left fun r a => h r (List.mem_range.mp a)
theorem oneRead (w : ℕ → ℕ) (j : ℕ) : readAt w j 1=[w j] := by simp [readAt]
theorem pieceRead {w : ℕ → ℕ} {j a b : ℕ} (l : 0 < k) (e : w (j+k)=b)
    (h : ∀ i, j < i → i < j+k → w i=a) :
    readAt w (j+1) k=List.replicate (k-1) a ++ [b] := by
  have t := splitRead w (j+1) (k-1) 1
  rw [Nat.sub_add_cancel l,show j+1+(k-1)=j+k by omega,oneRead,e] at t
  rw [t]
  have u : readAt w (j+1) (k-1) = readAt (fun _ => a) 0 (k-1) :=
    equalRead fun _ g => h _ (by omega) (by omega)
  rw [u];simp [readAt]
def strips (ts : List ℕ) := ts.flatMap fun t => List.replicate (t-1) 2 ++ [3]
theorem readRuns {v : ℕ → D M} {j : ℕ} (r : Runs M v j ts) :
    readAt (fun i => degree M (v i)) (j+1) ts.sum = strips ts := by
  induction ts generalizing j with
  | nil => simp [readAt,strips]
  | cons t ts ih =>
    obtain ⟨a,_,e,u,g⟩ := r
    rw [List.sum_cons,splitRead,pieceRead (a:=2) (b:=3) (by omega) e u,
      show j+1+t=j+t+1 by omega,ih g]
    simp [strips]
end AddHex

end

section
/- Words -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def joints (ks : List ℕ) := ks.reverse.flatMap fun i => List.replicate (4-i) 3 ++ [2]
theorem fitRead {w : ℕ → ℕ} (u : Fits w q ks) (b : w q=2) :
    readAt w 0 (q+1)=[2] ++ joints ks := by
  induction ks generalizing q with
  | nil =>
    have z : q=0 := u
    subst q;rw [oneRead,b];rfl
  | cons k ks ih =>
    obtain ⟨a,c,r,t,f,m,g⟩ := u
    subst q
    rw [show r+(5-k)+1=(r+1)+(5-k) by omega,splitRead,ih g f,Nat.zero_add,
      pieceRead (a:=3) (by omega) b m,show 5-k-1=4-k by omega]
    simp [joints]
theorem fullRead (d : D M) : boundaryWord M d=readAt (levels M d) 0 (outside M).card := by
  simp [boundaryWord,readAt,levels,along]
variable {m : ℕ} {w : ℕ → ℕ}
theorem outsideWord (u : Line M d k ts) (c : (outside M).card=k+ts.sum+m)
    (v : Rest M d (k+ts.sum) m w) :
    boundaryWord M d=[3] ++ strips (k::ts) ++ readAt w 1 (m-1) := by
  have j := u.lo
  have g := u.room
  have r : readAt (levels M d) (1+k) ts.sum=strips ts := by
    rw [←readRuns u.tail]
    apply equalRead
    intro i _
    rw [chain,show 1+k+i=k+(0+1+i) by omega];rfl
  have t : readAt (levels M d) (1+k+ts.sum) (m-1)=readAt w 1 (m-1) := by
    apply equalRead;intro i l
    rw [show 1+k+ts.sum+i=k+ts.sum+(1+i) by omega]
    exact v _ (by omega) (by omega)
  have a : levels M d (0+k)=3 := by rw [Nat.zero_add];exact u.slot.right
  have b : levels M d 0=3 := u.slot.left
  rw [fullRead,show (outside M).card=1+k+ts.sum+(m-1) by omega,splitRead,splitRead,splitRead,
    Nat.zero_add,Nat.zero_add,Nat.zero_add,t,r,oneRead,b,
    pieceRead (j:=0) (a:=2) (by omega) a (fun i h l => u.slot.mid i h (by omega))]
  simp [strips]
end AddHex

end

section
/- Inner -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

theorem firstCode {j : ℕ} (e : codes k ts=j::ks) : lastK k ts=j := by
  unfold codes at e
  rw [←List.map_reverse] at e
  unfold lastK
  cases g : ts.reverse with
  | nil => simp [g] at e;exact e.1
  | cons x xs => simp [g] at e;exact e.1
variable {m : ℕ} {w : ℕ → ℕ}
theorem innerWord (u : Profile M d (codes k ts)) (b : 0 < m)
    (c : (outside M).card=Width (codes k ts)+1+m)
    (v : Rest M d (6-lastK k ts) m w) :
    ∃ (x : D M) (j : ℕ) (L : List ℕ), codes k ts=j::L ∧ x ∈ outside M ∧
    along M x (Width L)=d ∧
    boundaryWord M x=[2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2]) ++ readAt w 1 (m-1) := by
  obtain ⟨j,L,r,y,a,l,e,_,hi,z,f,g⟩ := u
  have q := width_eq g
  have t := firstCode e
  rw [t] at v
  rw [e] at c
  change (outside M).card=5-j+Width L+1+m at c
  refine ⟨y,j,L,e,a,by rw [q,z],?_⟩
  have h : readAt (levels M y) (r+1+(6-j)) (m-1)=readAt w 1 (m-1) := by
    apply equalRead
    intro i b'
    rw [levels,show r+1+(6-j)+i=r+(6-j+(1+i)) by omega,←chain,z]
    exact v _ (by omega) (by omega)
  have p' : levels M y r=2 := f.1
  have end' : levels M y (r+(6-j))=2 := f.2.1
  rw [fullRead,show (outside M).card=r+1+(6-j)+(m-1) by omega,splitRead,splitRead,
    Nat.zero_add,Nat.zero_add,h,fitRead g p',
    pieceRead (a:=3) (by omega) end' f.2.2,show 6-j-1=5-j by omega]
end AddHex

end

section
/- Parse -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

variable {w : ℕ → ℕ}
theorem parsePiece (a b : ℕ) (t : 0 < k)
    (e : readAt w (q+1) k=List.replicate (k-1) a ++ [b]) :
    w (q+k)=b ∧ ∀ i, q < i → i < q+k → w i=a := by
  have g (j : ℕ) (l : j < k) :
      (List.replicate (k-1) a ++ [b])[j]?=some (w (q+1+j)) := by
    rw [←e];simp [readAt,l]
  constructor
  · have h := g (k-1) (by omega)
    rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self,
      show q+1+(k-1)=q+k by omega] at h
    exact (Option.some.inj h).symm
  · intro i u v
    have h := g (i-(q+1)) (by omega)
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_replicate,if_pos (by omega),
      Nat.add_sub_of_le (by omega)] at h
    exact (Option.some.inj h).symm

def Bounds (ks : List ℕ) := ∀ j ∈ ks, 3 ≤ j ∧ j≤4
theorem bounded (l : legal k ts) : Bounds (codes k ts) := by
  intro j m
  simp [codes] at m
  rcases m with ⟨i,a,rfl⟩|rfl
  · have h := l.2.2 i a;omega
  · exact ⟨l.1,l.2.1⟩

theorem parseFit (h : Bounds ks) (e : readAt w 0 (Width ks+1)=[2] ++ joints ks) :
    Fits w (Width ks) ks ∧ w (Width ks)=2 := by
  induction ks with
  | nil =>
    change readAt w 0 1=[2] at e
    rw [oneRead] at e
    exact ⟨rfl,(List.cons.inj e).1⟩
  | cons j js ih =>
    obtain ⟨a,b⟩ := h j (by simp)
    have l : Width (j::js)=Width js+(5-j) := Nat.add_comm _ _
    have z : joints (j::js)=joints js ++ (List.replicate (4-j) 3 ++ [2]) := by simp [joints]
    rw [l,show Width js+(5-j)+1=Width js+1+(5-j) by omega,splitRead,Nat.zero_add,z,
      ←List.append_assoc] at e
    have r : (readAt w 0 (Width js+1)).length=([2] ++ joints js).length := by
      have t := congrArg List.length e
      simp only [List.length_append,readAt,List.length_map,List.length_range,List.length_replicate,
        List.length_cons,List.length_nil] at t ⊢
      omega
    obtain ⟨u,v⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m)) (List.append_inj_left e r)
    have y := List.append_inj_right e r
    rw [show 4-j=5-j-1 by omega] at y
    obtain ⟨i,f⟩ := parsePiece 3 2 (by omega) y
    rw [l];exact ⟨⟨a,b,_,rfl,v,f,u⟩,i⟩
end AddHex

end

section
/- Target -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

theorem jointsLen (h : Bounds ks) : (joints ks).length=Width ks := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    have b := (h j (by simp)).2
    have u := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    have e : joints (j::js)=joints js ++ (List.replicate (4-j) 3 ++ [2]) := by simp [joints]
    rw [e,List.length_append,u]
    change Width js+_=5-j+Width js
    simp;omega

variable {m : ℕ} {w : ℕ → ℕ}
def Shape (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ) (y : Mark) :=
  Proper p y.map ∧ ∃ (x : D y.map) (j : ℕ) (L : List ℕ), codes k ts=j::L ∧ x ∈ outside y.map ∧
    along y.map x (Width L)=y.dart ∧
    boundaryWord y.map x=[2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2]) ++ readAt w 1 (m-1)

theorem hexShapeTarget (l : legal k ts) (b : 0 < m) : HexSmall p k ts m w=Shape p k ts m w := by
  funext y
  apply propext
  constructor
  · rintro ⟨h,g,c,u⟩
    exact ⟨h,innerWord g b c u⟩
  rintro ⟨h,x,j,L,e,a,z,u⟩
  have v := bounded l
  rw [e] at v
  obtain ⟨lo,hi⟩ := v j (by simp)
  have f : Bounds L := fun i t => v i (List.mem_cons_of_mem _ t)
  have len := jointsLen f
  have c := congrArg List.length u
  simp only [List.length_append,List.length_cons,List.length_nil,readAt,List.length_map,
    List.length_range,List.length_replicate,boundaryWord,len] at c
  rw [fullRead,show (outside y.map).card=Width L+1+(6-j)+(m-1) by omega,
    splitRead,splitRead,Nat.zero_add,Nat.zero_add] at u
  have p₁ : (readAt (levels y.map x) 0 (Width L+1) ++
      readAt (levels y.map x) (Width L+1) (6-j)).length =
      ([2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2])).length := by
    simp [readAt,len];omega
  have p₂ : (readAt (levels y.map x) 0 (Width L+1)).length=([2] ++ joints L).length := by
    simp [readAt,len]
  have g := List.append_inj_left u p₁
  obtain ⟨t,i⟩ := parseFit f (List.append_inj_left g p₂)
  have o := List.append_inj_right g p₂
  rw [show 5-j=6-j-1 by omega] at o
  obtain ⟨r,s⟩ := parsePiece 3 2 (by omega) o
  have room : Width L+(6-j)<(outside y.map).card := by omega
  refine ⟨h,⟨j,L,Width L,x,a,room,e,lo,hi,z,⟨i,r,s⟩,t⟩,?_,?_⟩
  · rw [e];change _=5-j+Width L+1+m;omega
  · intro n an bn
    have D := congrArg (fun L : List ℕ => L[n-1]?) (List.append_inj_right u p₁)
    simp [readAt,show n-1 < m-1 by omega] at D
    rw [firstCode e,←z,levels,chain]
    rw [show Width L+(6-j+n)=Width L+1+(6-j)+(n-1) by omega]
    rw [show 1+(n-1)=n by omega] at D
    exact D
end AddHex

end

section
/- Special -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def Source (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ) (y : Mark) :=
  HexLarge p k ts m w y ∧ boundaryWord y.map y.dart=[3] ++ strips (k::ts) ++ readAt w 1 (m-1)

noncomputable def wordEquiv {m : ℕ} {w : ℕ → ℕ} (p : ℕ)
    (l : legal k ts) (b : 0 < m) (s : HexSafe m w) :
    MarkedClasses (Source p k ts m w) ≃ MarkedClasses (Shape p k ts m w) := by
  have e : Source p k ts m w=HexLarge p k ts m w := by
    funext y
    apply propext
    exact ⟨And.left,fun g => ⟨g,outsideWord g.2.1 g.2.2.1 g.2.2.2⟩⟩
  rw [e,←hexShapeTarget l b]; exact rowEquiv p l s

def singleTail (n i : ℕ) :=
  if i < 2*n then 3-i%2 else 2+i%2
def doubleTail (i : ℕ) := 3-i%2
def leg (n : ℕ) := List.replicate (n-1) 2 ++ [3]

theorem safeSingle (a : 0 < n) : HexSafe (4*n-1) (singleTail n) := by
  intro i h
  unfold singleTail
  split_ifs <;> omega
theorem safeDouble (a : 1 < n) : HexSafe (2*n-2) doubleTail := by
  intro i h
  unfold doubleTail
  omega
theorem legMem {i : ℕ} (h : i ∈ leg n) : i=2 ∨ i=3 := by
  simp [leg] at h
  aesop

noncomputable def oneSide (a : 0 < n) :
    MarkedClasses (Source 3 3 (leg n) (4*n-1) (singleTail n)) ≃
    MarkedClasses (Shape 3 3 (leg n) (4*n-1) (singleTail n)) :=
  wordEquiv 3 ⟨by decide,by decide,fun _ h => legMem h⟩ (by omega) (safeSingle a)
noncomputable def twoSides (a : 1 < n) :
    MarkedClasses (Source 3 3 (leg n ++ leg n) (2*n-2) doubleTail) ≃
    MarkedClasses (Shape 3 3 (leg n ++ leg n) (2*n-2) doubleTail) :=
  wordEquiv 3 ⟨by decide,by decide,fun _ h => (List.mem_append.mp h).elim legMem legMem⟩
    (by omega) (safeDouble a)
end AddHex

end

section
/- Pairs -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def pairs (n : ℕ) := (List.replicate n [2,3]).flatten
theorem pairSucc : pairs (n+1)=pairs n ++ [2,3] := by simp [pairs,List.replicate_succ']
theorem frontSucc : pairs (n+1)=[2,3] ++ pairs n := by simp [pairs,List.replicate_succ]
theorem readPair (w : ℕ → ℕ) (q : ℕ)
    (h : ∀ i < n, w (q+2*i)=2 ∧ w (q+2*i+1)=3) :
    readAt w q (2*n)=pairs n := by
  induction n with
  | zero => simp [pairs,readAt]
  | succ n ih =>
    obtain ⟨a,b⟩ := h n (by omega)
    rw [Nat.mul_succ,splitRead,ih (fun i g => h i (by omega)),pairSucc]
    have f := splitRead w (q+2*n) 1 1
    rw [oneRead,oneRead,a,b] at f
    rw [f];rfl
theorem endPair (w : ℕ → ℕ) (q : ℕ) (a : 0 < n)
    (h : ∀ i < n-1, w (q+2*i)=2 ∧ w (q+2*i+1)=3) (e : w (q+2*(n-1))=2) :
    readAt w q (2*n-1) ++ [3]=pairs n := by
  rw [show 2*n-1=2*(n-1)+1 by omega,splitRead,readPair w q h,oneRead,e,List.append_assoc]
  exact (pairSucc (n:=n-1)).symm.trans (congrArg pairs (Nat.sub_add_cancel a))
theorem tailOne (a : 0 < n) :
    readAt (singleTail n) 1 (4*n-1-1) ++ [3]=pairs (n-1) ++ side n := by
  rw [show 4*n-1-1=2*(n-1)+1+(2*n-1) by omega,splitRead,splitRead,
    readPair _ _ (by intro i l;unfold singleTail;split_ifs <;> omega),
    oneRead,show singleTail n (1+2*(n-1))=2 by unfold singleTail;split <;> omega,
    List.append_assoc,endPair _ _ a (by intro i l;unfold singleTail;split_ifs <;> omega)
      (by unfold singleTail;split <;> omega),List.append_assoc]
  rfl
theorem tailTwo (a : 1 < n) :
    readAt doubleTail 1 (2*n-2-1) ++ [3]=pairs (n-1) := by
  rw [show 2*n-2-1=2*(n-1)-1 by omega]
  exact endPair _ _ (by omega) (by intro i h;unfold doubleTail;omega) (by unfold doubleTail;omega)
end AddHex

end

section
/- Triangle -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

theorem stripAdd : strips (ts++ks) = strips ts ++ strips ks := by simp [strips]
theorem pairStrip : strips (List.replicate n 2)=pairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',stripAdd,ih,pairSucc];rfl
theorem triple (a : 0 < n) : [2,2,3] ++ pairs (n-1)=side n := by
  have t := (frontSucc (n:=n-1)).symm.trans (congrArg pairs (Nat.sub_add_cancel a))
  exact congrArg (List.cons 2) t
theorem legStrips : strips (leg n)=pairs (n-1) ++ [2,2,3] := by
  rw [leg,stripAdd,pairStrip];rfl
theorem firstStrip : strips (3::ts)=[2,2,3] ++ strips ts := rfl

theorem originalOne (a : 0 < n) {y : Mark}
    (s : Source 3 3 (leg n) (4*n-1) (singleTail n) y) :
    boundaryWord y.map y.dart ++ [3] = [3] ++ boundary n := by
  rw [s.2,firstStrip,legStrips,List.append_assoc,tailOne a,boundary,←triple a]
  simp only [List.append_assoc]
theorem originalTwo (a : 1 < n) {y : Mark}
    (s : Source 3 3 (leg n ++ leg n) (2*n-2) doubleTail y) :
    boundaryWord y.map y.dart ++ [3] = [3] ++ boundary n := by
  rw [s.2,firstStrip,stripAdd,legStrips,List.append_assoc,tailTwo a,boundary,←triple (by omega : 0 < n)]
  simp only [List.append_assoc]
end AddHex

end

section
/- Reduced -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def revPairs (n : ℕ) := (List.replicate n [3,2]).flatten
theorem switch : [2] ++ revPairs n = pairs n ++ [2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : revPairs (n+1)=revPairs n ++ [3,2] := by simp [revPairs,List.replicate_succ']
    rw [t,←List.append_assoc,ih,pairSucc,List.append_assoc,List.append_assoc]
    rfl

def run3 (n : ℕ) := List.replicate n 3
theorem codeOne (a : 0 < n) : codes 3 (leg n)=4::run3 n := by
  have t : run3 n=List.replicate (n-1) 3 ++ [3] := by
    rw [←List.replicate_succ',Nat.sub_add_cancel a];rfl
  rw [t];simp [codes,leg]
theorem codeTwo (a : 0 < n) :
    codes 3 (leg n ++ leg n)=4::(run3 (n-1) ++ [4] ++ run3 n) := by
  have t : codes 3 (leg n ++ leg n) = (List.map (·+1) (leg n)).reverse ++ codes 3 (leg n) :=
    by simp [codes]
  rw [t,codeOne a];simp [leg,run3]
theorem joint3 : joints (run3 n)=revPairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u : run3 (n+1)=3::run3 n := List.replicate_succ
    have t : revPairs (n+1)=revPairs n ++ [3,2] := by simp [revPairs,List.replicate_succ']
    rw [u,t,←ih];simp [joints]
theorem jointAdd : joints (ts++ks)=joints ks ++ joints ts := by simp [joints]
theorem suffixOne (a : 0 < n) :
    readAt (singleTail n) 1 (4*n-1-1)=pairs (n-1) ++ [2] ++ pairs (n-1) ++ [2] := by
  refine @List.append_cancel_right ℕ _ [3] _ ?_
  have e : side n=[2] ++ (pairs (n-1) ++ [2,3]) := congrArg (List.cons 2) ((pairSucc (n:=n-1)).symm.trans (congrArg pairs (Nat.sub_add_cancel a))).symm
  rw [tailOne a,e]
  simp only [List.append_assoc]
  rfl
theorem suffixTwo (a : 1 < n) :
    readAt doubleTail 1 (2*n-2-1)=pairs (n-2) ++ [2] := by
  refine @List.append_cancel_right ℕ _ [3] _ ?_
  rw [tailTwo a,List.append_assoc]
  exact (congrArg pairs (show n-1=n-2+1 by omega)).trans pairSucc
end AddHex

end

section
/- TriangleRow -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def reduced (a b c : ℕ) := pairs a ++ [2] ++ pairs b ++ [2] ++ pairs c ++ [2]
theorem rotateSide (a b c : ℕ) :
    [2] ++ reduced a b c=(side a ++ side b ++ side c) ++ [2] := by
  change _=([2] ++ pairs a ++ ([2] ++ pairs b) ++ ([2] ++ pairs c)) ++ [2]
  simp only [reduced,List.append_assoc]

def focus (a b c r : ℕ) (y : Mark) :=
  Proper 3 y.map ∧ ∃ x ∈ outside y.map, along y.map x r=y.dart ∧ boundaryWord y.map x=reduced a b c

theorem width3 : Width (run3 n)=2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : run3 (n+1)=3::run3 n := List.replicate_succ
    rw [t];change 2+Width (run3 n)=_;omega

theorem shapeEq {L : List ℕ} {m a b c r : ℕ} {w : ℕ → ℕ}
    (e : codes 3 ts=4::L) (f : Width L=r)
    (g : [2] ++ joints L ++ [3,2] ++ readAt w 1 (m-1)=reduced a b c) :
    Shape 3 3 ts m w=focus a b c r := by
  funext y
  apply propext
  constructor
  · rintro ⟨h,x,j,T,q,u,v,z⟩
    rw [e] at q
    obtain ⟨rfl,rfl⟩ := List.cons.inj q
    exact ⟨h,x,u,by rw [←f];exact v,z.trans g⟩
  · rintro ⟨h,x,u,v,z⟩
    exact ⟨h,x,4,L,e,u,by rw [f];exact v,z.trans g.symm⟩

noncomputable def triangleOne (a : 0 < n) :
    MarkedClasses (Source 3 3 (leg n) (4*n-1) (singleTail n)) ≃
    MarkedClasses (focus (n+1) (n-1) (n-1) (2*n)) := by
  have e : Shape 3 3 (leg n) (4*n-1) (singleTail n)=focus (n+1) (n-1) (n-1) (2*n) := by
    apply shapeEq (codeOne a) width3
    rw [joint3,switch,suffixOne a,reduced,pairSucc]
    simp only [List.append_assoc]
    rfl
  rw [←e];exact oneSide a

noncomputable def triangleTwo (a : 1 < n) :
    MarkedClasses (Source 3 3 (leg n ++ leg n) (2*n-2) doubleTail) ≃
    MarkedClasses (focus n n (n-2) (4*n-1)) := by
  have l : 0 < n := by omega
  have r : Width (run3 (n-1) ++ [4] ++ run3 n)=4*n-1 := by
    simp only [Width,List.map_append,List.sum_append]
    change Width (run3 (n-1))+1+Width (run3 n)=_
    rw [width3,width3];omega
  have e : Shape 3 3 (leg n ++ leg n) (2*n-2) doubleTail=focus n n (n-2) (4*n-1) := by
    apply shapeEq (codeTwo l) r
    have g : revPairs (n-1) ++ [3,2]=revPairs n := by
      have h : revPairs (n-1+1)=revPairs (n-1) ++ [3,2] := by simp [revPairs,List.replicate_succ']
      rwa [Nat.sub_add_cancel l,eq_comm] at h
    rw [jointAdd,jointAdd,joint3,joint3,show joints [4]=[2] by rfl,suffixTwo a,
      ←List.append_assoc [2] (revPairs n),switch (n:=n),List.append_assoc (pairs n ++ [2]),List.append_assoc [2],g,switch]
    simp only [reduced,List.append_assoc]
  rw [←e];exact twoSides a
end AddHex

end

section
/- Edge -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

def edgeSize (M : MapData) (d : D M) (j : ℕ) := (orbit (face M) (M.flip (along M d j))).card
variable {z : D N}
theorem sameEdge (r : Records p d k ts z) (u : Line M d k ts) (i : ℕ)
    (b : k+ts.sum+i < (outside M).card) :
    edgeSize N z (6-lastK k ts+i)=edgeSize M d (k+ts.sum+i) := by
  induction r with
  | @last M d k w X =>
    have j := u.hi
    have e : X.behind i = along X.K.small X.frame.mark (6-k+i) := by
      have g : face X.K.small X.nextD=along X.K.small X.frame.mark (6-k) := by
        rw [Disk.Output.nextD,along,←mul_apply,←pow_succ',show 5-k+1=6-k by omega]
      change along _ (face _ _) i=_
      rw [g,chain]
    change edgeSize _ _ (6-k+i)=_
    unfold edgeSize
    rw [←e,X.tailSize i (by omega),w.end_eq X,List.sum_nil,Nat.add_zero,←chain]
    rfl
  | @next M N d z k t ts w X _ ih =>
    have j := u.hi
    have c := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at c
    rw [List.sum_cons] at b
    rw [lastK_cons,ih (shiftLine u X) (by omega),List.sum_cons]
    have g : along X.K.small X.nextD (t+1+ts.sum+i)=X.behind (t+ts.sum+i) := by
      rw [show t+1+ts.sum+i=t+ts.sum+i+1 by omega,along,pow_succ,mul_apply];rfl
    unfold edgeSize
    rw [g,X.tailSize _ (by omega),w.end_eq X,
      show k+(t+ts.sum)+i=k+(t+ts.sum+i) by omega,←chain]
    rfl
end AddHex

end

section
/- Hit -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

variable {z : D N}
theorem selected (r : Records p d k ts z) (u : Line M d k ts)
    (i : ℕ) (b : i < k+ts.sum) : edgeSize M d i=6 := by
  induction r generalizing i with
  | last w X =>
    have a := sameOrb (orb.mp (w.sub X.frame.cut.localData (Slot.mem (i:=i) (by simpa using b))))
    exact (congrArg Finset.card a).symm.trans u.size
  | @next M N d z k t ts w X _ ih =>
    by_cases j : i < k
    · have a := sameOrb (orb.mp (w.sub X.frame.cut.localData (Slot.mem j)))
      exact (congrArg Finset.card a).symm.trans u.size
    rw [List.sum_cons] at b
    have l := u.room
    rw [List.sum_cons] at l
    have a := ih (shiftLine u X) (i-k+1) (by omega)
    have g : along X.K.small X.nextD (i-k+1)=X.behind (i-k) := by
      rw [along,pow_succ,mul_apply];rfl
    unfold edgeSize at a
    rw [g,X.tailSize _ (by omega),w.end_eq X] at a
    change edgeSize M d i=6
    have y : along M (along M d k) (i-k)=along M d i := by rw [chain,Nat.add_sub_of_le (by omega)]
    unfold edgeSize
    rw [←y];exact a

theorem enumerate (a : d ∈ outside M) (h : x ∈ outside M) :
    ∃ i < (outside M).card, along M d i=x := by
  let L := (outside M).card
  have v : (range L).image (along M d) ⊆ outside M := by
    intro y b; obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact orb.mpr (sameCycle_pow_right.mpr (orb.mp a))
  have t := eq_of_subset_of_card_le v (by
    rw [card_image_iff.mpr (by
      intro i hi j hj e
      exact le_antisymm (le_of_not_gt fun g => powersDistinct a (mem_range.mp hi) g e.symm)
        (le_of_not_gt fun g => powersDistinct a (mem_range.mp hj) g e)),card_range])
  rw [←t] at h
  obtain ⟨i,b,e⟩ := mem_image.mp h
  exact ⟨i,mem_range.mp b,e⟩

def visible (M : MapData) (z : D M) (k : ℕ) (ts : List ℕ) (m : ℕ) :=
  ∃ i < m, edgeSize M z (6-lastK k ts+i)=5

theorem hitRow {m : ℕ} (h : Proper p M) (u : Line M d k ts) (r : Records p d k ts z)
    (l : (outside M).card=k+ts.sum+m) :
    Hit M ↔ visible N z k ts m := by
  constructor
  · rintro ⟨x,a,F,g,f,w⟩
    obtain ⟨i,b,rfl⟩ := enumerate u.slot.outer a
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_erase.mp g).2
    have t : edgeSize M d i=5 := (congrArg Finset.card (sameOrb (orb.mp w))).symm.trans f
    have e : k+ts.sum ≤ i := by
      by_contra n
      rw [selected r u i (by omega)] at t
      contradiction
    exact ⟨i-(k+ts.sum),by omega,by rw [sameEdge r u _ (by omega),Nat.add_sub_of_le e,t]⟩
  · rintro ⟨i,g,f⟩
    rw [sameEdge r u i (by omega)] at f
    have y : along M d (k+ts.sum+i) ∈ outside M :=
      orb.mpr (sameCycle_pow_right.mpr (orb.mp u.slot.outer))
    exact ⟨_,y,_,(interior _ _).mpr (Disk.Output.otherFace h.basic y),f,memOrb _ _⟩
end AddHex

end

section
/- RimEquiv -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}


def LargeHit (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ) (y : Mark) :=
  HexLarge p k ts m w y ∧ Hit y.map
def SmallHit (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ) (y : Mark) :=
  HexSmall p k ts m w y ∧ visible y.map y.dart k ts m
noncomputable def rimEquiv {m : ℕ} {w : ℕ → ℕ} (p : ℕ) (l : legal k ts) (s : HexSafe m w) :
    MarkedClasses (LargeHit p k ts m w) ≃ MarkedClasses (SmallHit p k ts m w) := by
  let A := LargeHit p k ts m w
  let B := SmallHit p k ts m w
  have f (x : Subtype A) : ∃ y : Subtype B, Records p x.val.dart k ts y.val.dart := by
    obtain ⟨y,a,b⟩ := down l s x.property.1
    exact ⟨⟨y,a,(hitRow x.property.1.1 x.property.1.2.1 b x.property.1.2.2.1).mp x.property.2⟩,b⟩
  have g (y : Subtype B) : ∃ x : Subtype A, Records p x.val.dart k ts y.val.dart := by
    obtain ⟨x,a,b⟩ := up l y.property.1
    exact ⟨⟨x,a,(hitRow a.1 a.2.1 b a.2.2.1).mpr y.property.2⟩,b⟩
  let F (x : Subtype A) := (f x).choose
  let G (y : Subtype B) := (g y).choose
  have h (x : Subtype A) : Records p x.val.dart k ts (F x).val.dart := (f x).choose_spec
  have j (y : Subtype B) : Records p (G y).val.dart k ts y.val.dart := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk (rel B) (F x)) (fun x y e =>
    Quot.sound ((isoRow (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk (rel A) (G y)) (fun x y e =>
    Quot.sound ((isoRow (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=rel A) (a:=G (F u)) (b:=u)
      ((isoRow (j (F u)) (h u)).mpr (sameSelf (F u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=rel B) (a:=F (G u)) (b:=u)
      ((isoRow (h (G u)) (j u)).mp (sameSelf (G u).val))
end AddHex

end

section
/- Official -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

theorem patchAt (h : Proper 3 M) (g : Hit M) (a : d ∈ outside M) (v : degree M d=3)
    (w : boundaryWord M d ++ [3]=[3] ++ boundary n) : IsPatch (boundary n) M := by
  have u : levels M d (outside M).card=3 := by rw [levels,lap a,v]
  have f := splitRead (levels M d) 0 (outside M).card 1
  rw [Nat.zero_add,oneRead,u,←fullRead,w,Nat.add_comm,splitRead,oneRead] at f
  have b : levels M d 0=3 := v
  rw [b,Nat.zero_add] at f
  have z : boundaryWord M (face M d) = boundary n := by
    rw [fullRead,←List.append_cancel_left f]
    apply equalRead
    intro i _
    rw [Nat.zero_add,levels,levels,along,along,Nat.add_comm,pow_succ,mul_apply]
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,_⟩ := toPatch h g
  exact ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,_,(out_step _).mpr a,.inl z⟩

abbrev Sector1 (n : ℕ) := LargeHit 3 3 (leg n) (4*n-1) (singleTail n)
abbrev Sector2 (n : ℕ) := LargeHit 3 3 (leg n ++ leg n) (2*n-2) doubleTail

theorem officialOne (a : 0 < n) {y : Mark} (z : Sector1 n y) : IsPatch (boundary n) y.map := by
  obtain ⟨⟨h,r,c,u⟩,g⟩ := z
  exact patchAt h g r.slot.outer r.slot.left
    (originalOne a (y:=y) ⟨⟨h,r,c,u⟩,outsideWord r c u⟩)
theorem officialTwo (a : 1 < n) {y : Mark} (z : Sector2 n y) : IsPatch (boundary n) y.map := by
  obtain ⟨⟨h,r,c,u⟩,g⟩ := z
  exact patchAt h g r.slot.outer r.slot.left
    (originalTwo a (y:=y) ⟨⟨h,r,c,u⟩,outsideWord r c u⟩)
end AddHex

end

section
/- FinalRow -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}

noncomputable def rimTriangleOne (a : 0 < n) :
    MarkedClasses (LargeHit 3 3 (leg n) (4*n-1) (singleTail n)) ≃
    MarkedClasses (fun y => focus (n+1) (n-1) (n-1) (2*n) y ∧ visible y.map y.dart 3 (leg n) (4*n-1)) := by
  have e : Shape 3 3 (leg n) (4*n-1) (singleTail n)=focus (n+1) (n-1) (n-1) (2*n) := by
    apply shapeEq (codeOne a) width3
    rw [joint3,switch,suffixOne a,reduced,pairSucc]
    simp only [List.append_assoc]
    rfl
  have U : legal 3 (leg n) := ⟨by decide,by decide,fun _ h => legMem h⟩
  have V := rimEquiv 3 U (safeSingle a)
  unfold SmallHit at V
  rw [hexShapeTarget U (by omega : 0 < (4*n-1)),e] at V
  exact V
noncomputable def rimTriangleTwo (a : 1 < n) :
    MarkedClasses (LargeHit 3 3 (leg n ++ leg n) (2*n-2) doubleTail) ≃
    MarkedClasses (fun y => focus n n (n-2) (4*n-1) y ∧ visible y.map y.dart 3 (leg n ++ leg n) (2*n-2)) := by
  have l : 0 < n := by omega
  have r : Width (run3 (n-1) ++ [4] ++ run3 n)=4*n-1 := by
    simp only [Width,List.map_append,List.sum_append]
    change Width (run3 (n-1))+1+Width (run3 n)=_
    rw [width3,width3];omega
  have e : Shape 3 3 (leg n ++ leg n) (2*n-2) doubleTail=focus n n (n-2) (4*n-1) := by
    apply shapeEq (codeTwo l) r
    have g : revPairs (n-1) ++ [3,2]=revPairs n := by
      have h : revPairs (n-1+1)=revPairs (n-1) ++ [3,2] := by simp [revPairs,List.replicate_succ']
      rwa [Nat.sub_add_cancel l,eq_comm] at h
    rw [jointAdd,jointAdd,joint3,joint3,show joints [4]=[2] by rfl,suffixTwo a,
      ←List.append_assoc [2] (revPairs n),switch (n:=n),List.append_assoc (pairs n ++ [2]),List.append_assoc [2],g,switch]
    simp only [reduced,List.append_assoc]
  have U : legal 3 (leg n ++ leg n) := ⟨by decide,by decide,fun _ h => (List.mem_append.mp h).elim legMem legMem⟩
  have V := rimEquiv 3 U (safeDouble a)
  unfold SmallHit at V
  rw [hexShapeTarget U (by omega : 0 < (2*n-2)),e] at V
  exact V
end AddHex

end

section
/- Cut2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}

structure Cut2 (M N : MapData) (a b : D M) where
  i : D M → D N
  u : D N
  v : D N
  inj : Function.Injective i
  iu : ∀ x, i x ≠ u
  iv : ∀ x, i x ≠ v
  uv : u≠v
  cover : ∀ d, (∃ x, i x=d) ∨ d=u ∨ d=v
  ja : M.flip a=b
  jb : M.flip b=a
  out : a ∈ outside M
  inn : b ∉ outside M
  mark : i a ∈ outside N
  turn : ∀ x, N.turn (i x)=i (M.turn x)
  tu : N.turn u=v
  tv : N.turn v=u
  fa : N.flip (i a)=v
  fb : N.flip (i b)=u
  fu : N.flip u=i b
  fv : N.flip v=i a
  flip : ∀ x, x≠a → x≠b → N.flip (i x)=i (M.flip x)

namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem ne : a≠b := fun e => s.inn (e ▸ s.out)
theorem stepA : face N (s.i a)=s.u := by rw [face,mul_apply,s.fa,s.tv]
theorem stepB : face N (s.i b)=s.v := by rw [face,mul_apply,s.fb,s.tu]
theorem stepU : face N s.u=s.i (face M a) := by rw [face,mul_apply,s.fu,s.turn,face,mul_apply,s.ja]
theorem stepV : face N s.v=s.i (face M b) := by rw [face,mul_apply,s.fv,s.turn,face,mul_apply,s.jb]
theorem plain (d : D M) (h : d≠a) (g : d≠b) : face N (s.i d)=s.i (face M d) := by
  rw [face,mul_apply,s.flip _ h g,s.turn];rfl
theorem fwd (h : (face M).SameCycle x y) : (face N).SameCycle (s.i x) (s.i y) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    apply ih.trans
    generalize ((face M)^n) x=d
    by_cases h : d=a
    · rw [h,←s.stepU,←s.stepA];exact (step _ _).trans (step _ _)
    by_cases g : d=b
    · rw [g,←s.stepV,←s.stepB];exact (step _ _).trans (step _ _)
    rw [←s.plain d h g];exact step _ _
theorem uc : (face N).SameCycle (s.i a) s.u := by rw [←s.stepA];exact step _ _
theorem vc : (face N).SameCycle (s.i b) s.v := by rw [←s.stepB];exact step _ _
theorem sameF : (face N).SameCycle (s.i x) (s.i y) ↔ (face M).SameCycle x y := by
  refine ⟨fun h => ?_,s.fwd⟩
  let P (d : D N) := (∃ z, s.i z=d ∧ (face M).SameCycle x z) ∨
    (d=s.u ∧ (face M).SameCycle x a) ∨ (d=s.v ∧ (face M).SameCycle x b)
  have go (d) : P d → P (face N d) := by
    rintro (⟨z,rfl,c⟩|⟨rfl,c⟩|⟨rfl,c⟩)
    · by_cases t : z=a
      · subst z;exact .inr (.inl ⟨s.stepA,c⟩)
      by_cases l : z=b
      · subst z;exact .inr (.inr ⟨s.stepB,c⟩)
      exact .inl ⟨_,(s.plain z t l).symm,c.trans (step _ _)⟩
    · exact .inl ⟨_,s.stepU.symm,c.trans (step _ _)⟩
    · exact .inl ⟨_,s.stepV.symm,c.trans (step _ _)⟩
  have all (n : ℕ) : P (((face N)^n) (s.i x)) := by
    induction n with
    | zero => exact .inl ⟨_,rfl,SameCycle.rfl⟩
    | succ n ih => rw [pow_succ',mul_apply];exact go _ ih
  obtain ⟨n,e⟩ := h.exists_nat_pow_eq
  have t := all n;rw [e] at t
  rcases t with ⟨z,f,c⟩|⟨f,_⟩|⟨f,_⟩
  · rwa [←s.inj f]
  · exact (s.iu _ f).elim
  · exact (s.iv _ f).elim
end Cut2
end Bisect

end

section
/- Verts -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
theorem oldR (d : D M) (n : ℕ) : (N.turn^n) (s.i d)=s.i ((M.turn^n) d) := by
  induction n with
  | zero => rfl
  | succ n h => rw [pow_succ',pow_succ',mul_apply,mul_apply,h,s.turn]
theorem vo (d : D M) : orbit N.turn (s.i d)=(orbit M.turn d).image s.i := by
  ext z;rw [orb,mem_image]
  constructor
  · intro h;obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    exact ⟨_,orb.mpr (sameCycle_pow_right.mpr SameCycle.rfl),(s.oldR d n).symm⟩
  · rintro ⟨x,g,rfl⟩;exact transport s.i (fun z => (s.turn z).symm) (orb.mp g)
theorem vt : N.turn.SameCycle (s.i x) (s.i y) ↔ M.turn.SameCycle x y := by
  rw [←orb,s.vo];simp [mem_image,s.inj.eq_iff]
theorem nu (d : D M) : ¬ N.turn.SameCycle (s.i d) s.u := by
  rw [←orb,s.vo];rintro h;obtain ⟨z,_,g⟩ := mem_image.mp h;exact s.iu z g
theorem nv (d : D M) : ¬ N.turn.SameCycle (s.i d) s.v := by
  rw [←orb,s.vo];rintro h;obtain ⟨z,_,g⟩ := mem_image.mp h;exact s.iv z g
theorem uvR : N.turn.SameCycle s.u s.v := (step _ _).trans (s.tu.sameCycle _)
theorem sep : ¬ (face N).SameCycle s.u s.v := by
  intro h;exact s.inn (orb.mpr ((orb.mp s.out).trans (s.sameF.mp (s.uc.trans (h.trans s.vc.symm)))))
theorem rim : s.i x ∈ outside N ↔ x ∈ outside M := by
  constructor
  · intro h;exact orb.mpr ((orb.mp s.out).trans (s.sameF.mp ((orb.mp s.mark).symm.trans (orb.mp h))))
  · intro h;exact orb.mpr ((orb.mp s.mark).trans (s.fwd ((orb.mp s.out).symm.trans (orb.mp h))))
include s in
theorem val (h : Proper p M) : Valence N := by
  intro d
  rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
  · have g : degree N (s.i x)=degree M x := by rw [degree,s.vo,card_image_of_injective _ s.inj];rfl
    rw [g]
    rcases h.valence x with e|⟨e,y,m,v⟩
    · exact .inl e
    exact .inr ⟨e,_,s.rim.mpr m,s.vt.mpr v⟩
  · exact .inr ⟨AddHex.Site.two s.uv s.tu s.tv,_,orb.mpr ((orb.mp s.mark).trans s.uc),SameCycle.rfl⟩
  · exact .inr ⟨AddHex.Site.two s.uv.symm s.tv s.tu,_,orb.mpr ((orb.mp s.mark).trans s.uc),s.uvR.symm⟩
end Cut2
end Bisect

end

section
/- Valid2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
theorem ab (h : Local M) : ¬ N.turn.SameCycle (s.i a) (s.i b) := by
  rw [s.vt,←s.ja];exact h.loop _
theorem fromA (h : Local M) (g : N.turn.SameCycle (s.i a) (s.i x))
    (t : N.turn.SameCycle (N.flip (s.i a)) (N.flip (s.i x))) : a=x := by
  by_cases j : x=a
  · exact j.symm
  by_cases k : x=b
  · subst x;exact (s.ab h g).elim
  rw [s.fa,s.flip x j k] at t;exact (s.nv _ t.symm).elim
theorem fromB (h : Local M) (g : N.turn.SameCycle (s.i b) (s.i x))
    (t : N.turn.SameCycle (N.flip (s.i b)) (N.flip (s.i x))) : b=x := by
  by_cases j : x=b
  · exact j.symm
  by_cases k : x=a
  · subst x;exact (s.ab h g.symm).elim
  rw [s.fb,s.flip x k j] at t;exact (s.nu _ t.symm).elim
theorem simpleOld (h : Local M) (g : N.turn.SameCycle (s.i x) (s.i y))
    (t : N.turn.SameCycle (N.flip (s.i x)) (N.flip (s.i y))) : x=y := by
  by_cases i : x=a
  · subst x;exact s.fromA h g t
  by_cases j : x=b
  · subst x;exact s.fromB h g t
  by_cases k : y=a
  · subst y;exact (s.fromA h g.symm t.symm).symm
  by_cases l : y=b
  · subst y;exact (s.fromB h g.symm t.symm).symm
  rw [s.flip _ i j,s.flip _ k l] at t
  exact h.simple _ _ (s.vt.mp g) (s.vt.mp t)
include s in
theorem basic (h : Proper p M) : Local N := by
  have l := h.basic
  constructor
  · intro d
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · by_cases i : x=a
      · rw [i,s.fa,s.fv]
      by_cases j : x=b
      · rw [j,s.fb,s.fu]
      rw [s.flip _ i j,s.flip _ (fun t => j (M.flip.injective (t.trans s.jb.symm)))
        (fun t => i (M.flip.injective (t.trans s.ja.symm))),l.inv]
    · rw [s.fu,s.fb]
    · rw [s.fv,s.fa]
  · intro d
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · by_cases i : x=a
      · rw [i,s.fa];exact s.nv _
      by_cases j : x=b
      · rw [j,s.fb];exact s.nu _
      rw [s.flip _ i j,s.vt];exact l.loop _
    · rw [s.fu];exact fun g => s.nu _ g.symm
    · rw [s.fv];exact fun g => s.nv _ g.symm
  · intro d e g t
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl <;> rcases s.cover e with ⟨y,rfl⟩|rfl|rfl
    · exact congrArg s.i (s.simpleOld l g t)
    · exact (s.nu _ g).elim
    · exact (s.nv _ g).elim
    · exact (s.nu _ g.symm).elim
    · rfl
    · rw [s.fu,s.fv] at t;exact (s.ab l t.symm).elim
    · exact (s.nv _ g.symm).elim
    · rw [s.fu,s.fv] at t;exact (s.ab l t).elim
    · rfl
  · intro d e t g
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl <;> rcases s.cover e with ⟨y,rfl⟩|rfl|rfl
    · exact congrArg s.i (l.faceSimple _ _ (s.sameF.mp t) (s.vt.mp g))
    · exact (s.nu _ g).elim
    · exact (s.nv _ g).elim
    · exact (s.nu _ g.symm).elim
    · rfl
    · exact (s.sep t).elim
    · exact (s.nv _ g.symm).elim
    · exact (s.sep t.symm).elim
    · rfl
  · exact fun d => (s.val h d).imp_right And.left
end Cut2
end Bisect

end

section
/- Faces2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def lift (F : Finset (D M)) :=
  (F.image s.i ∪ (if a ∈ F then {s.u} else ∅)) ∪ (if b ∈ F then {s.v} else ∅)
theorem mem (F : Finset (D M)) (z : D M) : s.i z ∈ s.lift F ↔ z ∈ F := by
  unfold lift;split_ifs <;> simp [mem_image,s.inj.eq_iff,s.iu,s.iv]
theorem inject : Function.Injective s.lift := by
  intro F G e;ext z;rw [←s.mem,←s.mem G,e]
theorem liftF (z : D M) : s.lift (orbit (face M) z)=orbit (face N) (s.i z) := by
  ext d
  rcases s.cover d with ⟨y,rfl⟩|rfl|rfl
  · rw [s.mem,orb,orb,s.sameF]
  · have t : s.u ∈ orbit (face N) (s.i z) ↔ a ∈ orbit (face M) z := by
      rw [orb,orb,←s.sameF];exact ⟨fun h => h.trans s.uc.symm,fun h => h.trans s.uc⟩
    rw [t];unfold lift;split_ifs <;> simp_all [mem_image,s.iu,s.uv]
  · have t : s.v ∈ orbit (face N) (s.i z) ↔ b ∈ orbit (face M) z := by
      rw [orb,orb,←s.sameF];exact ⟨fun h => h.trans s.vc.symm,fun h => h.trans s.vc⟩
    rw [t];unfold lift;split_ifs <;> simp_all [mem_image,s.iv,s.uv.symm]
theorem outer : s.lift (outside M)=outside N := by
  rw [show outside M=orbit (face M) a from sameOrb (orb.mp s.out),s.liftF]
  exact (sameOrb (orb.mp s.mark)).symm
theorem faces : (orbits (face M)).image s.lift=orbits (face N) := by
  ext F
  constructor
  · intro h;obtain ⟨G,m,rfl⟩ := mem_image.mp h
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    rw [s.liftF];exact memOrbs _ _
  · intro h;obtain ⟨d,_,rfl⟩ := mem_image.mp h
    rcases s.cover d with ⟨y,rfl⟩|rfl|rfl
    · exact mem_image.mpr ⟨_,memOrbs _ y,s.liftF y⟩
    · exact mem_image.mpr ⟨_,memOrbs _ a,(s.liftF a).trans (sameOrb s.uc)⟩
    · exact mem_image.mpr ⟨_,memOrbs _ b,(s.liftF b).trans (sameOrb s.vc)⟩
theorem insideEq : (inside M).image s.lift=inside N := by
  rw [inside,inside,←s.faces,←s.outer ]
  ext F;rw [mem_image,mem_erase,mem_image]
  constructor
  · rintro ⟨G,m,rfl⟩;exact ⟨fun e => (mem_erase.mp m).1 (s.inject e),G,(mem_erase.mp m).2,rfl⟩
  · rintro ⟨e,G,m,rfl⟩;exact ⟨G,mem_erase.mpr ⟨fun j => e (congrArg s.lift j),m⟩,rfl⟩
theorem changed {F : Finset (D M)} (m : F ∈ inside M) :
    (s.lift F).card=if F=orbit (face M) b then F.card+1 else F.card := by
  obtain ⟨n,g⟩ := mem_erase.mp m
  obtain ⟨z,_,rfl⟩ := mem_image.mp g
  have j : a ∉ orbit (face M) z := fun h => n ((sameOrb (orb.mp h)).trans (sameOrb (orb.mp s.out)).symm)
  have u : s.v ∉ (orbit (face M) z).image s.i := by simp [mem_image,s.iv]
  rw [lift,if_neg j,union_empty];simp only [orb,eqOrb]
  split
  · rw [union_comm,singleton_union,card_insert_of_notMem u,card_image_of_injective _ s.inj]
  · rw [union_empty,card_image_of_injective _ s.inj]
end Cut2
end Bisect

end

section
/- Count2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem sizes : N.size=M.size+2 := by
  have e : (univ : Finset (D N))=insert s.u (insert s.v (univ.image s.i)) := by
    ext d; simp only [mem_univ,mem_insert,mem_image,true_and,true_iff]
    rcases s.cover d with t|t|t
    · exact .inr (.inr t)
    · exact .inl t
    · exact .inr (.inl t)
  have z := congrArg Finset.card e
  rw [card_insert_of_notMem (by simp [s.uv,mem_image,s.iu]),card_insert_of_notMem
    (by simp [mem_image,s.iv]),card_image_of_injective _ s.inj,card_univ,card_univ,
    Fintype.card_fin,Fintype.card_fin] at z
  exact z

include s in
theorem vertices : (orbits N.turn).card=(orbits M.turn).card+1 := by
  have e : orbits N.turn=insert (orbit N.turn s.u) ((orbits M.turn).image (image s.i)) := by
    ext F;rw [mem_insert]
    constructor
    · intro h;obtain ⟨d,_,rfl⟩ := mem_image.mp h
      rcases s.cover d with ⟨z,rfl⟩|rfl|rfl
      · exact .inr (mem_image.mpr ⟨_,memOrbs _ z,(s.vo z).symm⟩)
      · exact .inl rfl
      · exact .inl (sameOrb s.uvR.symm)
    · rintro (rfl|g)
      · exact memOrbs _ _
      obtain ⟨F,h,rfl⟩ := mem_image.mp g
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      rw [←s.vo];exact memOrbs _ _
  have t : Function.Injective (image s.i) := by
    intro F G g;ext x
    have v := congrArg (fun U : Finset (D N) => s.i x ∈ U) g
    simpa [mem_image,s.inj.eq_iff] using v
  have m : orbit N.turn s.u ∉ (orbits M.turn).image (image s.i) := by
    intro g;obtain ⟨F,_,h⟩ := mem_image.mp g
    have v := memOrb N.turn s.u
    rw [←h] at v;obtain ⟨x,_,u⟩ := mem_image.mp v
    exact s.iu x u
  rw [e,card_insert_of_notMem m,card_image_of_injective _ t]
include s in
theorem euler : Euler M ↔ Euler N := by
  have t := congrArg Finset.card s.faces
  rw [card_image_of_injective _ s.inject] at t
  have z := s.sizes
  have v := s.vertices
  unfold Euler;omega
include s in
theorem pent (l : (orbit (face M) b).card=5) :
    ((inside N).filter (fun F => F.card=5)).card+1=
    ((inside M).filter (fun F => F.card=5)).card := by
  let U := (inside M).filter (fun F => F.card=5)
  have m : orbit (face M) b ∈ U := mem_filter.mpr ⟨(interior _ _).mpr s.inn,l⟩
  have e : (inside N).filter (fun F => F.card=5)=(U.erase (orbit (face M) b)).image s.lift := by
    ext F;rw [mem_filter,←s.insideEq]
    constructor
    · rintro ⟨h,c⟩
      obtain ⟨G,g,rfl⟩ := mem_image.mp h
      rw [s.changed g] at c
      split at c
      · rename_i t;rw [t,l] at c;contradiction
      · rename_i t;exact mem_image.mpr ⟨G,mem_erase.mpr ⟨t,mem_filter.mpr ⟨g,c⟩⟩,rfl⟩
    · intro h
      obtain ⟨G,g,rfl⟩ := mem_image.mp h
      obtain ⟨t,r⟩ := mem_erase.mp g
      obtain ⟨v,c⟩ := mem_filter.mp r
      exact ⟨mem_image_of_mem _ v,by rw [s.changed v,if_neg t,c]⟩
  rw [e,card_image_of_injective _ s.inject,card_erase_add_one m]
end Cut2
end Bisect

end

section
/- Promote -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem conn (h : Proper p M) : Connected N := by
  let R := ReflTransGen (adjacent N)
  have reach (d : D N) : ∃ x, R d (s.i x) ∧ R (s.i x) d := by
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨x,.refl,.refl⟩
    · exact ⟨b,.single (.inr s.fu),.single (.inr s.fb)⟩
    · exact ⟨a,.single (.inr s.fv),.single (.inr s.fa)⟩
  intro d e
  obtain ⟨x,hx,_⟩ := reach d
  obtain ⟨y,_,hy⟩ := reach e
  suffices ∀ u v, ReflTransGen (adjacent M) u v → R (s.i u) (s.i v) from
    hx.trans ((this x y (h.conn _ _)).trans hy)
  intro u v t
  induction t with
  | refl => exact .refl
  | @tail z w _ g ih =>
    apply ih.trans
    rcases g with e|rfl
    · exact .single (.inl (s.vt.mpr e))
    by_cases l : z=a
    · subst z;rw [s.ja]
      exact .tail (.tail (.single (.inr s.fa)) (.inl s.uvR.symm)) (.inr s.fu)
    by_cases q : z=b
    · subst z;rw [s.jb]
      exact .tail (.tail (.single (.inr s.fb)) (.inl s.uvR)) (.inr s.fv)
    exact .single (.inr (s.flip _ l q))

include s in
theorem promote (h : Proper (p+1) M) (l : (orbit (face M) b).card=5) : Proper p N := by
  refine ⟨s.basic h,s.conn h,s.euler.mp h.euler,s.val h,?_,Nat.succ.inj ((s.pent l).trans h.count)⟩
  intro F m
  rw [←s.insideEq] at m
  obtain ⟨G,g,rfl⟩ := mem_image.mp m
  rw [s.changed g]
  split
  · subst G;rw [l];exact .inr rfl
  exact h.sizes _ g
end Cut2
end Bisect

end

section
/- Build2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
abbrev Flags (M : MapData) := D M ⊕ Bool
def J (a b : D M) : Flags M → Flags M
  | .inl z => if z=a then .inr true else if z=b then .inr false else .inl (M.flip z)
  | .inr false => .inl b
  | .inr true => .inl a

theorem build (h : Local M) (m : a ∈ outside M) :
    ∃ N, Nonempty (Cut2 M N a (M.flip a)) := by
  let b := M.flip a
  have n : b ∉ outside M := Disk.Output.otherFace h m
  have t : b≠a := fun e => n (e.symm ▸ m)
  have inv : Function.Involutive (J a b) := by
    rintro (z|(_|_))
    · by_cases q : z=a
      · simp [J,q]
      by_cases w : z=b
      · simp [J,w,t]
      have r : M.flip z ≠ a := fun e => w ((h.inv z).symm.trans (congrArg M.flip e))
      have u : M.flip z ≠ b := fun e => q (M.flip.injective e)
      simp [J,q,w,r,u,h.inv]
    · simp [J,t]
    · simp [J]
  let e := Fintype.equivFin (Flags M)
  let R := Equiv.Perm.sumCongr M.turn (Equiv.swap false true)
  let N : MapData := ⟨_,e.permCongr (Function.Involutive.toPerm _ inv),e.permCongr R,e (.inl a)⟩
  have jf (z : Flags M) : N.flip (e z)=e (J a b z) := by
    change e (J a b (e.symm (e z)))=_
    rw [Equiv.symm_apply_apply]
  have tr (z : Flags M) : N.turn (e z)=e (R z) := by
    change e (R (e.symm (e z)))=_
    rw [Equiv.symm_apply_apply]
  refine ⟨N,⟨⟨fun x => e (.inl x),e (.inr false),e (.inr true),
    fun _ _ q => Sum.inl.inj (e.injective q),by simp,by simp,by simp,?_,rfl,h.inv _,m,n,
    memOrb (face N) N.root,fun x => tr (.inl x),tr (.inr false),tr (.inr true),
    ?_,?_,jf (.inr false),jf (.inr true),?_⟩⟩⟩
  · intro d;obtain ⟨z|(_|_),rfl⟩ := e.surjective d
    · exact .inl ⟨_,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rw [jf];simp [J]
  · change N.flip (e (.inl b))=_
    rw [jf];simp [J,t]
  · intro x g l;rw [jf];simp [J,g,show x≠b from l]
end Bisect

end

section
/- Undo2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def splice (N : MapData) (d z : D N) :=
  if z=d then N.flip (face N d) else if z=N.flip (face N d) then d else N.flip z
theorem recover (z : D M) : splice N (s.i a) (s.i z)=s.i (M.flip z) := by
  rw [splice,s.stepA,s.fu]
  by_cases h : z=a
  · simp [h,s.ja]
  by_cases g : z=b
  · simp [g,s.jb,s.ne.symm,s.inj.eq_iff]
  simp [s.inj.eq_iff,h,g,s.flip _ h g]
theorem kept (z : D N) : (∃ x, s.i x=z) ↔ z≠face N (s.i a) ∧ z≠N.flip (s.i a) := by
  rw [s.stepA,s.fa]
  constructor
  · rintro ⟨x,rfl⟩;exact ⟨s.iu _,s.iv _⟩
  · rintro ⟨h,g⟩;exact (s.cover z).resolve_right (not_or.mpr ⟨h,g⟩)
variable {P Q : MapData} {c d : D P} (t : Cut2 P Q c d)
include s t in
theorem undo (h : SameMarked N Q (s.i a) (t.i c)) : SameMarked M P a c := by
  obtain ⟨e,f,r,m⟩ := h
  have u : e s.u=t.u := by rw [←s.stepA,face,mul_apply,r,f,m];exact t.stepA
  have v : e s.v=t.v := by rw [←s.fa,f,m,t.fa]
  have b' : e (s.i b)=t.i d := by rw [←s.fu,f,u,t.fu]
  have ex (x : D M) : ∃ y, t.i y=e (s.i x) := by
    rw [t.kept,t.stepA,t.fa,←u,←v]
    exact ⟨fun g => s.iu _ (e.injective g),fun g => s.iv _ (e.injective g)⟩
  choose g l using ex
  have bij : Function.Bijective g := by
    constructor
    · intro x y h;apply s.inj;apply e.injective;rw [←l,←l,h]
    intro y
    obtain ⟨z,hz⟩ := e.surjective (t.i y)
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨x,t.inj ((l x).trans hz)⟩
    · exact (t.iu _ (hz.symm.trans u)).elim
    · exact (t.iv _ (hz.symm.trans v)).elim
  refine ⟨Equiv.ofBijective g bij,?_,?_,t.inj ((l a).trans m)⟩
  · intro x;apply t.inj
    change t.i (g _) = t.i (P.flip (g x))
    rw [l,←s.recover,←t.recover,l,splice,splice,s.stepA,t.stepA,s.fu,t.fu,
      ←m,←b']
    simp only [apply_ite e,Equiv.apply_eq_iff_eq,f]
  · intro x;apply t.inj
    change t.i (g _) = t.i (P.turn (g x))
    rw [l,←s.turn,r,←t.turn,l]
end Cut2
end Bisect

end

section
/- Mirror2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def label : Flags M → D N
  | .inl x => s.i x
  | .inr false => s.u
  | .inr true => s.v
noncomputable def coords : Flags M ≃ D N := Equiv.ofBijective s.label (by
  constructor
  · rintro (x|(_|_)) (y|(_|_)) <;>
      simp [label,s.inj.eq_iff,s.iu,s.iv,s.uv,s.uv.symm,Ne.symm (s.iu _),Ne.symm (s.iv _)]
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩)
variable {P Q : MapData} {c d : D P} (t : Cut2 P Q c d)

theorem mirror (e : D M ≃ D P) (f : ∀ z, e (M.flip z)=P.flip (e z))
    (g : ∀ z, P.turn (e (M.turn z))=e z) (m : e a=d) :
    ∃ E : D N ≃ D Q, (∀ z, E (N.flip z)=Q.flip (E z)) ∧
    (∀ z, Q.turn (E (N.turn z))=E z) ∧ E (s.i a)=t.i d ∧ E s.u=t.v := by
  let E := s.coords.symm.trans ((Equiv.sumCongr e (Equiv.swap false true)).trans t.coords)
  have old (z : D M) : E (s.i z)=t.i (e z) := by
    change E (s.coords (.inl z))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have U : E s.u=t.v := by
    change E (s.coords (.inr false))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have V : E s.v=t.u := by
    change E (s.coords (.inr true))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have l : e b=c := by rw [←s.ja,f,m,t.jb]
  refine ⟨E,?_,?_,by rw [old,m],U⟩
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · by_cases h : x=a
      · subst x;rw [s.fa,V,old,m,t.fb]
      by_cases j : x=b
      · subst x;rw [s.fb,U,old,l,t.fa]
      rw [s.flip _ h j,old,old,f,t.flip _ (fun q => j (e.injective (q.trans l.symm)))
        (fun q => h (e.injective (q.trans m.symm)))]
    · rw [s.fu,old,l,U,t.fv]
    · rw [s.fv,old,m,V,t.fu]
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · rw [s.turn,old,old,t.turn,g]
    · rw [s.tu,U,V,t.tu]
    · rw [s.tv,U,V,t.tv]

theorem direct (e : D M ≃ D P) (f : ∀ z, e (M.flip z)=P.flip (e z))
    (g : ∀ z, e (M.turn z)=P.turn (e z)) (m : e a=c) :
    ∃ E : D N ≃ D Q, (∀ z, E (N.flip z)=Q.flip (E z)) ∧
    (∀ z, E (N.turn z)=Q.turn (E z)) ∧ E (s.i a)=t.i c ∧ E s.u=t.u := by
  let E := s.coords.symm.trans ((Equiv.sumCongr e (Equiv.refl Bool)).trans t.coords)
  have old (z : D M) : E (s.i z)=t.i (e z) := by
    change E (s.coords (.inl z))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have U : E s.u=t.u := by
    change E (s.coords (.inr false))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have V : E s.v=t.v := by
    change E (s.coords (.inr true))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have l : e b=d := by rw [←s.ja,f,m,t.ja]
  refine ⟨E,?_,?_,by rw [old,m],U⟩
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · by_cases h : x=a
      · subst x;rw [s.fa,V,old,m,t.fa]
      by_cases j : x=b
      · subst x;rw [s.fb,U,old,l,t.fb]
      rw [s.flip _ h j,old,old,f,t.flip _ (fun q => h (e.injective (q.trans m.symm)))
        (fun q => j (e.injective (q.trans l.symm)))]
    · rw [s.fu,old,l,U,t.fu]
    · rw [s.fv,old,m,V,t.fv]
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · rw [s.turn,old,old,t.turn,g]
    · rw [s.tu,U,V,t.tu]
    · rw [s.tv,U,V,t.tv]

end Cut2
end Bisect

end

section
/- Terminal2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem terminal (l : (orbit (face M) b).card=5) :
    Hit N ↔ ∃ x ∈ outside M, ∃ F ∈ inside M, F.card=5 ∧ M.flip x ∈ F ∧ b ∉ F := by
  have eq (F : Finset (D M)) (g : F ∈ inside M) : b ∈ F ↔ F=orbit (face M) b := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_erase.mp g).2
    rw [orb,eqOrb]
  have new (F : Finset (D M)) (_g : F ∈ inside M) (m : b ∉ F) : s.v ∉ s.lift F := by
    unfold lift;rw [if_neg m];split <;> simp [mem_image,s.iv,s.uv.symm]
  constructor
  · rintro ⟨z,o,G,g,r,u⟩
    rw [←s.insideEq] at g
    obtain ⟨F,h,rfl⟩ := mem_image.mp g
    rw [s.changed h] at r
    have n : b ∉ F := by
      intro m;rw [(eq F h).mp m,if_pos rfl,l] at r;contradiction
    rw [if_neg (mt (eq F h).mpr n)] at r
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · have y := s.rim.mp o
      by_cases j : x=a
      · subst x;rw [s.fa] at u;exact (new _ h n u).elim
      rw [s.flip x j (fun t => s.inn (t ▸ y)),s.mem] at u
      exact ⟨x,y,F,h,r,u,n⟩
    · rw [s.fu,s.mem] at u;exact (n u).elim
    · exact (s.inn (s.rim.mp (orb.mpr ((orb.mp o).trans s.vc.symm)))).elim
  · rintro ⟨x,o,F,h,r,u,n⟩
    have j : x≠a := by rintro rfl;rw [s.ja] at u;exact n u
    refine ⟨s.i x,s.rim.mpr o,s.lift F,?_,?_,?_⟩
    · rw [←s.insideEq];exact mem_image_of_mem _ h
    · rw [s.changed h,if_neg (mt (eq F h).mpr n),r]
    · rw [s.flip x j (fun t => s.inn (t ▸ o)),s.mem];exact u
open AddHex
include s in
theorem reduce (h : Proper 3 M) (l : (orbit (face M) b).card=5)
    {z : D N} {k : ℕ} {ts : List ℕ} (r : Line N z k ts) (g : Guard N z) :
    ∃ (P : MapData) (y : D P), Proper 2 P ∧ Profile P y (codes k ts) ∧
      Records 2 z k ts y ∧ P.size+2*(k+ts.sum+ts.length)=M.size+2 := by
  obtain ⟨P,y,_,u,v,_,q,_⟩ := markedPeel (s.promote h l) r g
  exact ⟨P,y,v,afterRow u r r.slot.outer (q:=0) (ks:=[]) rfl
    (by simpa using r.room) rfl,u,q.trans s.sizes⟩
end Cut2
end Bisect

end

section
/- Word2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
open AddHex
include s in
theorem perimeter : (outside N).card=(outside M).card+1 := by
  rw [←s.outer,lift,if_pos s.out,if_neg s.inn,union_empty,union_comm,singleton_union,
    card_insert_of_notMem (by simp [mem_image,s.iu]),card_image_of_injective _ s.inj]

theorem insertWord {k n : ℕ} (o : x ∈ outside M) (m : ((face M)^k) x=a)
    (l : (outside M).card=k+1+n) :
    boundaryWord N (s.i x)=readAt (levels M x) 0 (k+1) ++ [2] ++ readAt (levels M x) (k+1) n := by
  have out (j : ℕ) : ((face M)^j) x≠b := fun e =>
    s.inn (e ▸ (show ((face M)^j) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o))))
  have pre (j : ℕ) (g : j ≤ k) : ((face N)^j) (s.i x)=s.i (((face M)^j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,ih (by omega),
        s.plain _ (fun e => powersDistinct o (by omega : k < (outside M).card)
          (by omega : j < k) (e.trans m.symm)) (out j)]
  have mid : ((face N)^(k+1)) (s.i x)=s.u := by
    rw [pow_succ',mul_apply,pre k le_rfl,m,s.stepA]
  have post (j : ℕ) (g : j ≤ n) :
      ((face N)^(k+1+1+j)) (s.i x)=s.i (((face M)^(k+1+j)) x) := by
    induction j with
    | zero => rw [Nat.add_zero,Nat.add_zero,pow_succ',mul_apply,mid,s.stepU,pow_succ',mul_apply,m]
    | succ j ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc (k+1) j,pow_succ',pow_succ',mul_apply,mul_apply,
        ih (by omega),s.plain _ (fun e => powersDistinct o (by omega : k+1+j < (outside M).card)
          (by omega : k < k+1+j) (m.trans e.symm)) (out _)]
  have deg (z : D M) : degree N (s.i z)=degree M z := by
    rw [degree,s.vo,card_image_of_injective _ s.inj];rfl
  have A : readAt (levels N (s.i x)) 0 (k+1)=readAt (levels M x) 0 (k+1) := by
    apply equalRead;intro j g;simp only [levels,along,Nat.zero_add,pre j (by omega),deg]
  have B : readAt (levels N (s.i x)) (k+1+1) n=readAt (levels M x) (k+1) n := by
    apply equalRead;intro j g;simp only [levels,along,post j (by omega),deg]
  have C : levels N (s.i x) (k+1)=2 := by
    rw [levels,along,mid];exact Site.two s.uv s.tu s.tv
  rw [fullRead,s.perimeter,l,show k+1+n+1=k+1+1+n by omega,splitRead _ 0 (k+1+1) n,
    splitRead _ 0 (k+1) 1,Nat.zero_add,Nat.zero_add,A,B,oneRead,C]
end Cut2
end Bisect

end

section
/- Four2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
open AddHex
theorem splitSide {j k : ℕ} {w : List ℕ} (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord M x=side (j+k) ++ w) :
    boundaryWord N (s.i x)=side j ++ side k ++ w := by
  have L : (side j).length=2*j+1 := by
    clear m u
    induction j with
    | zero => rfl
    | succ j ih =>
      have e : side (j+1)=side j ++ [2,3] := by simp [side,List.replicate_succ']
      rw [e,List.length_append,ih];simp;omega
  have E : side (j+k) = side j ++ pairs k := by
    simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
  rw [E,List.append_assoc] at u
  have l := congrArg List.length u
  rw [boundaryWord,List.length_map,List.length_range,List.length_append,L] at l
  rw [fullRead,l,splitRead,Nat.zero_add] at u
  have z : (readAt (levels M x) 0 (2*j+1)).length=(side j).length := by simp [readAt,L]
  rw [s.insertWord o m l,List.append_inj_left u z,List.append_inj_right u z]
  simp [side,pairs]
theorem triangle {j k : ℕ} (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord M x=boundary (j+k)) :
    boundaryWord N (s.i x)=side j ++ side k ++ side (j+k) ++ side (j+k) := by
  rw [boundary,List.append_assoc] at u
  rw [s.splitSide o m u,List.append_assoc (side j ++ side k)]
include s in
theorem linked (h : Proper 3 M) (l : (orbit (face M) b).card=5)
    {z : D N} {k m : ℕ} {ts : List ℕ} {w : ℕ → ℕ}
    (r : Line N z k ts) (q : legal k ts) (g : HexSafe m w) (pos : 0 < m)
    (c : (outside M).card+1=k+ts.sum+m) (v : Rest N z (k+ts.sum) m w) :
    ∃ y : Mark, Shape 2 k ts m w y ∧ Records 2 z k ts y.dart := by
  have A : HexLarge 2 k ts m w ⟨N,z⟩ := ⟨s.promote h l,r,s.perimeter.trans c,v⟩
  rw [←hexShapeTarget q pos]
  exact down q g A
end Cut2
end Bisect

end

section
/- Contract -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
open Cut2
theorem contract (h : Local N) (d : D N) (o : d ∈ outside N)
    (deg : degree N (face N d)=2) :
    ∃ (M : MapData) (a b : D M) (s : Cut2 M N a b), s.i a=d := by
  let u := face N d
  let v := N.flip d
  let w := N.flip u
  have uv : u≠v := h.move _
  have du : d≠u := (h.next_ne _).symm
  have dv : d≠v := fun e => h.loop d (e.sameCycle _)
  have wu : w≠u := fun e => h.loop u (e.symm.sameCycle _)
  have wv : w≠v := fun e => du (N.flip.injective e.symm)
  have vd : N.flip v=d := h.inv _
  have uw : N.flip w=u := h.inv _
  have dw : d≠w := fun e => uv (by rw [show v=N.flip d from rfl,e,uw])
  have tv : N.turn v=u := rfl
  have tu : N.turn u=v := (h.ofTwo deg (tailFlip d).symm uv).1
  let K := {z : D N // z≠u ∧ z≠v}
  let A : K := ⟨d,du,dv⟩
  let B : K := ⟨w,wu,wv⟩
  let R (z : K) : K := ⟨N.turn z.val,
    fun e => z.property.2 (N.turn.injective (e.trans tv.symm)),
    fun e => z.property.1 (N.turn.injective (e.trans tu.symm))⟩
  have ir : Function.Injective R := fun _ _ e => Subtype.ext (N.turn.injective (congrArg Subtype.val e))
  have keep (z : K) : Cut2.splice N d z.val≠u ∧ Cut2.splice N d z.val≠v := by
    change (if z.val=d then w else if z.val=w then d else N.flip z.val)≠u ∧
      (if z.val=d then w else if z.val=w then d else N.flip z.val)≠v
    split_ifs
    · exact ⟨wu,wv⟩
    · exact ⟨du,dv⟩
    · rename_i a b
      exact ⟨fun e => b (N.flip.injective (e.trans uw.symm)),fun e => a (N.flip.injective e)⟩
  let J (z : K) : K := ⟨_,keep z⟩
  have ja : J A=B := by apply Subtype.ext;change Cut2.splice N d d=w;simp [Cut2.splice,w,u]
  have jb : J B=A := by apply Subtype.ext;change Cut2.splice N d w=d;rw [Cut2.splice,if_neg dw.symm,if_pos rfl]
  have jt (z : K) (a : z≠A) (b : z≠B) : (J z).val=N.flip z.val := by
    change Cut2.splice N d z.val=_
    rw [Cut2.splice,if_neg (fun e => a (Subtype.ext e)),if_neg (fun e => b (Subtype.ext e))]
  have ij : Function.Involutive J := by
    intro z
    by_cases a : z=A
    · rw [a,ja,jb]
    by_cases b : z=B
    · rw [b,jb,ja]
    have f := jt z a b
    have q : J z≠A := fun e => z.property.2 (N.flip.injective (f.symm.trans ((congrArg Subtype.val e).trans vd.symm)))
    have t : J z≠B := fun e => z.property.1 (N.flip.injective (f.symm.trans (congrArg Subtype.val e)))
    exact Subtype.ext ((jt _ q t).trans ((congrArg N.flip f).trans (h.inv _)))
  let e := Fintype.equivFin K
  let M : MapData := ⟨_,e.permCongr (Function.Involutive.toPerm _ ij),
    e.permCongr (Equiv.ofBijective R (Finite.injective_iff_bijective.mp ir)),e A⟩
  let i (x : D M) := (e.symm x).val
  have I (z : K) : i (e z)=z.val := by simp [i]
  have F (z : K) : M.flip (e z)=e (J z) := by
    change e (J (e.symm (e z)))=_
    rw [Equiv.symm_apply_apply]
  have T (x : D M) : N.turn (i x)=i (M.turn x) := by
    change _=i (e (R (e.symm x)));rw [I]
  have f (x : D M) (a : x≠e A) (b : x≠e B) : N.flip (i x)=i (M.flip x) := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [F,I,I,jt _ (fun h => a (congrArg e h)) (fun h => b (congrArg e h))]
  have ia : i (e A)=d := I A
  have ib : i (e B)=w := I B
  have g (x : D M) : (face N).SameCycle (i x) (i (face M x)) := by
    change (face N).SameCycle (i x) (i (M.turn (M.flip x)))
    rw [←T]
    by_cases a : x=e A
    · rw [a,F,ja,ia,ib];exact (step _ d).trans (step (face N) u)
    by_cases b : x=e B
    · rw [b,F,jb,ia,ib]
      have r : face N w=v := by rw [face,mul_apply,uw,tu]
      rw [←vd]
      exact ((step _ w).trans (r.sameCycle _)).trans (step (face N) v)
    rw [←f _ a b];exact step _ _
  have inn : e B ∉ outside M := by
    intro m
    have walk (n : ℕ) : i (((face M)^n) M.root) ∈ outside N := by
      induction n with
      | zero => exact (show i (e A) ∈ outside N by rw [ia];exact o)
      | succ n t => rw [pow_succ',mul_apply];exact orb.mpr ((orb.mp t).trans (g _))
    obtain ⟨n,hn⟩ := (orb.mp m).exists_nat_pow_eq
    have z := walk n
    rw [hn,ib] at z
    exact Disk.Output.otherFace h ((out_step d).mpr o) z
  refine ⟨M,e A,e B,⟨i,u,v,fun _ _ h => e.symm.injective (Subtype.ext h),
    fun x => (e.symm x).property.1,fun x => (e.symm x).property.2,uv,?_,by rw [F,ja],
    by rw [F,jb],memOrb _ _,inn,by rw [ia];exact o,T,tu,tv,by rw [ia],
    by rw [ib,uw],ib.symm,vd.trans ia.symm,f⟩,ia⟩
  intro z
  by_cases q : z=u ∨ z=v
  · exact .inr q
  exact .inl ⟨_,I ⟨z,not_or.mp q⟩⟩
end Bisect

end

section
/- Back2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
theorem deg (z : D M) : degree N (s.i z)=degree M z := by
  rw [degree,s.vo,card_image_of_injective _ s.inj];rfl
include s in
theorem inv (h : Local N) (x : D M) : M.flip (M.flip x)=x := by
  by_cases l : x=a
  · rw [l,s.ja,s.jb]
  by_cases k : x=b
  · rw [k,s.jb,s.ja]
  have r : M.flip x≠a := fun e => k (M.flip.injective (e.trans s.jb.symm))
  have t : M.flip x≠b := fun e => l (M.flip.injective (e.trans s.ja.symm))
  apply s.inj;rw [←s.flip _ r t,←s.flip x l k,h.inv]
include s in
theorem fs (h : Local N) : SimpleFaces M :=
  fun _ _ g v => s.inj (h.faceSimple _ _ (s.fwd g) (s.vt.mpr v))
include s in
theorem loops (h : Local N) (x : D M) : ¬ M.turn.SameCycle x (M.flip x) := by
  have ab : ¬ M.turn.SameCycle a b := by
    intro v
    have g := (step (face M) a)
    have t := (tailFlip a).symm
    rw [s.ja] at t
    have E := s.fs h _ _ g (v.trans t.symm)
    have z := h.two_ne (s.i a)
    rw [s.stepA,s.stepU,←E] at z;exact z rfl
  by_cases l : x=a
  · rw [l,s.ja];exact ab
  by_cases k : x=b
  · rw [k,s.jb];exact fun e => ab e.symm
  intro g;apply h.loop (s.i x);rw [s.flip _ l k];exact s.vt.mpr g
include s in
theorem valBack (h : Proper p N) : Valence M := by
  intro x
  have t := h.valence (s.i x)
  rw [s.deg] at t
  rcases t with g|⟨g,z,m,r⟩
  · exact .inl g
  rcases s.cover z with ⟨y,rfl⟩|rfl|rfl
  · exact .inr ⟨g,y,s.rim.mp m,s.vt.mp r⟩
  · exact (s.nu _ r).elim
  · exact (s.nv _ r).elim

theorem shortCycle {z : D M} (e : face M (face M z)=z) :
    (orbit (face M) z).card ≤ 2 := by
  refine le_trans (b := ({z,face M z} : Finset _).card) ?_ card_le_two
  apply card_le_card
  intro x m;obtain ⟨n,rfl⟩ := (orb.mp m).exists_nat_pow_eq
  clear m
  induction n with
  | zero => exact mem_insert_self _ _
  | succ n ih =>
    rw [pow_succ',mul_apply];simp only [mem_insert,mem_singleton] at *
    rcases ih with g|g
    · rw [g];exact .inr rfl
    · rw [g,e];exact .inl rfl
include s in
theorem parallel (h : Local N) (l : 2<(orbit (face M) x).card)
    (d : degree M (M.flip x)=2) (g : M.turn.SameCycle x y)
    (v : M.turn.SameCycle (M.flip x) (M.flip y)) : x=y := by
  by_contra ne
  have t := (h.ofTwo ((s.deg _).trans d) (s.vt.mpr v)
    (fun e => ne (M.flip.injective (s.inj e)))).1
  rw [s.turn] at t
  have e : face M x=M.flip y := s.inj t
  have f := (step (face M) x).trans (step _ _)
  have r := tailFlip (face M x)
  rw [e,s.inv h] at r;rw [←e] at r
  apply Nat.not_lt.mpr (shortCycle (s.fs h _ _ f (g.trans r)).symm) l
end Cut2
end Bisect

end

section
/- Down2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem connBack (h : Connected N) : Connected M := by
  let f (z : D N) : D M := Sum.elim id (fun _ => a) (s.coords.symm z)
  have L (z : Flags M) : f (s.coords z)=Sum.elim id (fun _ => a) z := by simp [f]
  have I (z : D M) : f (s.i z)=z := L (.inl z)
  have U : f s.u=a := L (.inr false)
  have V : f s.v=a := L (.inr true)
  have T (d e : D N) (t : adjacent N d e) : adjacent M (f d) (f e) := by
    rcases t with g|rfl
    · left
      rcases s.cover d with ⟨x,rfl⟩|rfl|rfl <;> rcases s.cover e with ⟨y,rfl⟩|rfl|rfl
      · rw [I,I];exact s.vt.mp g
      · exact (s.nu _ g).elim
      · exact (s.nv _ g).elim
      · exact (s.nu _ g.symm).elim
      · exact SameCycle.rfl
      · rw [U,V]
      · exact (s.nv _ g.symm).elim
      · rw [V,U]
      · exact SameCycle.rfl
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · by_cases m : x=a
      · rw [m,s.fa,V,I];exact .inl SameCycle.rfl
      by_cases n : x=b
      · rw [n,s.fb,U,I];exact .inr s.jb
      rw [s.flip _ m n,I,I];exact .inr rfl
    · rw [s.fu,U,I];exact .inr s.ja
    · rw [s.fv,V,I];exact .inl SameCycle.rfl
  intro d e
  rw [←I d,←I e]
  exact (h _ _).lift f T

include s in
theorem basicBack (h : Proper p N) (l : (orbit (face M) b).card=5)
    (m : 2<(outside M).card) (d : degree M a=2 ∨ degree M b=2) : Local M := by
  have A {z : D M} (g : M.turn.SameCycle a z)
      (v : M.turn.SameCycle (M.flip a) (M.flip z)) : a=z := by
    rcases d with t|t
    · apply M.flip.injective
      rw [←s.ja] at l
      apply s.parallel h.basic (by omega) (by rw [s.inv h.basic];exact t) v
      rw [s.inv h.basic,s.inv h.basic];exact g
    · apply s.parallel h.basic _ (by rw [s.ja];exact t) g v
      rw [←sameOrb (orb.mp s.out)];exact m
  have B {z : D M} (g : M.turn.SameCycle b z)
      (v : M.turn.SameCycle (M.flip b) (M.flip z)) : b=z := by
    rw [s.jb] at v
    have t := A v (by rw [s.ja,s.inv h.basic];exact g)
    exact M.flip.injective (s.jb.trans t)
  refine ⟨s.inv h.basic,s.loops h.basic,?_,s.fs h.basic,fun x => (s.deg x) ▸ h.basic.deg (s.i x)⟩
  intro x y g v
  by_cases i : x=a
  · subst x;exact A g v
  by_cases j : x=b
  · subst x;exact B g v
  by_cases k : y=a
  · subst y;exact (A g.symm v.symm).symm
  by_cases r : y=b
  · subst y;exact (B g.symm v.symm).symm
  exact s.inj (h.basic.simple _ _ (s.vt.mpr g) (by
    rw [s.flip x i j,s.flip y k r];exact s.vt.mpr v))
end Cut2
end Bisect

end

section
/- Result2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
open AddHex
theorem hexagon : six N (s.i a) ↔ (orbit (face M) b).card=5 := by
  have m := (interior _ _).mpr s.inn
  rw [six,s.fa,←sameOrb s.vc,←s.liftF,s.changed m,if_pos rfl]
  omega
theorem neighbor : degree N (s.i a)=2 ∨ degree N (face N (face N (s.i a)))=2 ↔
    degree M a=2 ∨ degree M b=2 := by
  rw [s.stepA,s.stepU,s.deg,s.deg];unfold degree;rw [←sameOrb (tailFlip a),s.ja]
include s in
theorem demote (h : Proper p N) (l : (orbit (face M) b).card=5)
    (m : 2<(outside M).card) (d : degree M a=2 ∨ degree M b=2) :
    Proper (p+1) M ∧ Hit M := by
  have i := (interior _ _).mpr s.inn
  refine ⟨⟨s.basicBack h l m d,s.connBack h.conn,s.euler.mpr h.euler,s.valBack h,?_,
    (s.pent l).symm.trans (congrArg Nat.succ h.count)⟩,a,s.out,_,i,l,by rw [s.ja];exact memOrb _ _⟩
  intro F g
  by_cases r : F=orbit (face M) b
  · exact .inl (r ▸ l)
  have t := h.sizes (s.lift F) (by rw [←s.insideEq];exact mem_image_of_mem _ g)
  rw [s.changed g,if_neg r] at t
  exact t

theorem reverseSplit (h : Proper p N) {z : D N} (o : z ∈ outside N)
    (deg : degree N (face N z)=2) (hex : six N z) (m : 3<(outside N).card)
    (near : degree N z=2 ∨ degree N (face N (face N z))=2) :
    ∃ (M : MapData) (a b : D M) (s : Cut2 M N a b), s.i a=z ∧
      Proper (p+1) M ∧ Hit M ∧ (orbit (face M) b).card=5 := by
  obtain ⟨M,a,b,s,rfl⟩ := contract h.basic z o deg
  have l := s.hexagon.mp hex
  rw [s.perimeter] at m
  have t := s.demote h l (by omega) (s.neighbor.mp near)
  exact ⟨M,a,b,s,rfl,t.1,t.2,l⟩
end Cut2
end Bisect

end

section
/- Rev2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def Rev (M P : MapData) (x : D M) (y : D P) :=
  ∃ e : D M ≃ D P, (∀ z, e (M.flip z)=P.flip (e z)) ∧
    (∀ z, P.turn (e (M.turn z))=e z) ∧ e x=y
variable {P Q : MapData} {c d : D P} (t : Cut2 P Q c d)
include s t in
theorem undoMirror (h : Rev N Q (s.i a) (t.i d)) : Rev M P a d := by
  obtain ⟨e,f,r,m⟩ := h
  have u : e s.v=t.u := by rw [←s.fa,f,m,t.fb]
  have v : e s.u=t.v := by apply Q.turn.injective;rw [←s.tv,r,u,t.tv]
  have b' : e (s.i b)=t.i c := by rw [←s.fu,f,v,t.fv]
  have ex (x : D M) : ∃ y, t.i y=e (s.i x) := by
    rw [t.kept,t.stepA,t.fa,←u,←v]
    exact ⟨fun g => s.iv _ (e.injective g),fun g => s.iu _ (e.injective g)⟩
  choose g l using ex
  have bij : Function.Bijective g := by
    constructor
    · intro x y h;apply s.inj;apply e.injective;rw [←l,←l,h]
    intro y
    obtain ⟨z,hz⟩ := e.surjective (t.i y)
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨x,t.inj ((l x).trans hz)⟩
    · exact (t.iv _ (hz.symm.trans v)).elim
    · exact (t.iu _ (hz.symm.trans u)).elim
  refine ⟨Equiv.ofBijective g bij,?_,?_,t.inj ((l a).trans m)⟩
  · intro x;apply t.inj
    change t.i (g _) = t.i (P.flip (g x))
    rw [l,←s.recover,←t.recover,l,splice,splice,s.stepA,t.stepA,s.fu,t.fu,
      ←m,←b']
    by_cases j : x=a
    · subst x;simp [s.inj.eq_iff,s.ne]
    by_cases k : x=b
    · subst x;simp [s.inj.eq_iff,s.ne.symm]
    simp [s.inj.eq_iff,j,k,f]
  · intro x;apply t.inj
    change t.i (P.turn (g (M.turn x)))=t.i (g x)
    rw [←t.turn,l,l,←s.turn,r]

end Cut2
end Bisect

end

section
/- Classes2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
open AddHex Cut2
def Five (p : ℕ) (x : Mark) :=
  Proper (p+1) x.map ∧ x.dart ∈ outside x.map ∧
  (orbit (face x.map) (x.map.flip x.dart)).card=5 ∧ 2<(outside x.map).card ∧
  (degree x.map x.dart=2 ∨ degree x.map (x.map.flip x.dart)=2)
def Six (p : ℕ) (x : Mark) :=
  Proper p x.map ∧ x.dart ∈ outside x.map ∧ six x.map x.dart ∧ 3<(outside x.map).card ∧
  degree x.map (face x.map x.dart)=2 ∧
  (degree x.map x.dart=2 ∨ degree x.map (face x.map (face x.map x.dart))=2)
def Link (x y : Mark) := ∃ s : Cut2 x.map y.map x.dart (x.map.flip x.dart), s.i x.dart=y.dart
theorem forth (x : Mark) (h : Five p x) : ∃ y : Mark, Six p y ∧ Link x y := by
  obtain ⟨h,o,l,m,g⟩ := h
  obtain ⟨N,⟨s⟩⟩ := build h.basic o
  refine ⟨⟨N,s.i x.dart⟩,⟨s.promote h l,s.mark,s.hexagon.mpr l,?_,?_,s.neighbor.mpr g⟩,s,rfl⟩
  · change 3<(outside N).card;rw [s.perimeter];omega
  · change degree N (face N (s.i x.dart))=2;rw [s.stepA];exact Site.two s.uv s.tu s.tv
theorem back (y : Mark) (h : Six p y) : ∃ x : Mark, Five p x ∧ Link x y := by
  obtain ⟨h,o,l,m,g,r⟩ := h
  obtain ⟨M,a,b,s,e,t,_,v⟩ := reverseSplit h o g l m r
  have j := s.ja
  subst b
  rw [←e] at r
  rw [s.perimeter] at m
  exact ⟨⟨M,a⟩,⟨t,s.out,v,Nat.lt_of_succ_lt_succ m,s.neighbor.mp r⟩,s,e⟩

def BisectionRel (mirror after : Bool) (x y : Mark) :=
  SameMarked x.map y.map x.dart y.dart ∨
  (mirror=true ∧ Rev x.map y.map x.dart (y.map.flip (if after then face y.map y.dart else y.dart)))
theorem compat (mirror : Bool) {x y z w : Mark} (h : Link x y) (g : Link z w) :
    BisectionRel mirror false x z ↔ BisectionRel mirror true y w := by
  obtain ⟨s,m⟩ := h
  obtain ⟨t,n⟩ := g
  unfold BisectionRel
  simp only [←m,←n,Bool.false_eq_true,if_false,if_true,t.stepA,t.fu]
  constructor
  · rintro (⟨e,f,r,i⟩|⟨b,e,f,r,i⟩)
    · obtain ⟨E,F,R,I,_⟩ := s.direct t e f r i
      exact .inl ⟨E,F,R,I⟩
    · obtain ⟨E,F,R,I,_⟩ := s.mirror t e f r i
      exact .inr ⟨b,E,F,R,I⟩
  · rintro (a|⟨b,c⟩)
    · exact .inl (s.undo t a)
    · exact .inr ⟨b,s.undoMirror t c⟩
end Bisect

end

section
/- Equiv2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
open AddHex
def relationOn (mirror after : Bool) (P : Mark → Prop) (x y : Subtype P) :=
  BisectionRel mirror after x.val y.val
noncomputable def splitEquiv (p : ℕ) (mirror : Bool) :
    Quot (relationOn mirror false (Five p)) ≃ Quot (relationOn mirror true (Six p)) := by
  let A := Five p
  let B := Six p
  let a := relationOn mirror false A
  let b := relationOn mirror true B
  have f (x : Subtype A) : ∃ y : Subtype B, Link x.val y.val := by
    obtain ⟨y,t,u⟩ := forth _ x.property
    exact ⟨⟨y,t⟩,u⟩
  have g (y : Subtype B) : ∃ x : Subtype A, Link x.val y.val := by
    obtain ⟨x,t,u⟩ := back _ y.property
    exact ⟨⟨x,t⟩,u⟩
  let F (x : Subtype A) := (f x).choose
  let G (y : Subtype B) := (g y).choose
  have h (x : Subtype A) : Link x.val (F x).val := (f x).choose_spec
  have j (y : Subtype B) : Link (G y).val y.val := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk b (F x)) (fun x y e =>
    Quot.sound ((compat mirror (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk a (G y)) (fun x y e =>
    Quot.sound ((compat mirror (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=a) (a:=G (F u)) (b:=u)
      ((compat mirror (j (F u)) (h u)).mpr (.inl (sameSelf (F u).val)))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=b) (a:=F (G u)) (b:=u)
      ((compat mirror (h (G u)) (j u)).mp (.inl (sameSelf (G u).val)))
end Bisect

end

section
/- Rims2 -/
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def contacts (M : MapData) := (inside M).filter (fun F => F.card=5 ∧ ∃ x ∈ outside M, M.flip x ∈ F)
theorem contactsExact (l : (orbit (face M) b).card=5) :
    contacts N=((contacts M).erase (orbit (face M) b)).image s.lift := by
  have eq (F : Finset (D M)) (g : F ∈ inside M) : b ∈ F ↔ F=orbit (face M) b := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_erase.mp g).2
    rw [orb,eqOrb]
  have new (F : Finset (D M)) (_g : F ∈ inside M) (m : b ∉ F) : s.v ∉ s.lift F := by
    unfold lift;rw [if_neg m];split <;> simp [mem_image,s.iv,s.uv.symm]
  ext G;rw [contacts,mem_filter,mem_image]
  constructor
  · rintro ⟨g,r,z,o,u⟩
    rw [←s.insideEq] at g
    obtain ⟨F,h,rfl⟩ := mem_image.mp g
    rw [s.changed h] at r
    have n : b ∉ F := by
      intro m;rw [(eq F h).mp m,if_pos rfl,l] at r;contradiction
    rw [if_neg (mt (eq F h).mpr n)] at r
    refine ⟨F,mem_erase.mpr ⟨mt (eq F h).mpr n,mem_filter.mpr ⟨h,r,?_⟩⟩,rfl⟩
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · have y := s.rim.mp o
      by_cases j : x=a
      · subst x;rw [s.fa] at u;exact (new _ h n u).elim
      rw [s.flip x j (fun t => s.inn (t ▸ y)),s.mem] at u
      exact ⟨x,y,u⟩
    · rw [s.fu,s.mem] at u;exact (n u).elim
    · exact (s.inn (s.rim.mp (orb.mpr ((orb.mp o).trans s.vc.symm)))).elim
  · rintro ⟨F,v,rfl⟩
    obtain ⟨t,w⟩ := mem_erase.mp v
    obtain ⟨h,r,x,o,u⟩ := mem_filter.mp w
    have n := mt (eq F h).mp t
    have j : x≠a := by rintro rfl;rw [s.ja] at u;exact n u
    refine ⟨?_,?_,s.i x,s.rim.mpr o,?_⟩
    · rw [←s.insideEq];exact mem_image_of_mem _ h
    · rw [s.changed h,if_neg (mt (eq F h).mpr n),r]
    · rw [s.flip x j (fun t => s.inn (t ▸ o)),s.mem];exact u

include s in
theorem contactsDrop (l : (orbit (face M) b).card=5) :
    (contacts N).card+1=(contacts M).card := by
  have m : orbit (face M) b ∈ contacts M := mem_filter.mpr
    ⟨(interior _ _).mpr s.inn,l,a,s.out,by rw [s.ja];exact memOrb _ _⟩
  rw [s.contactsExact l,card_image_of_injective _ s.inject,card_erase_add_one m]
include s in
theorem trichotomy (h : Proper 3 M) (l : (orbit (face M) b).card=5) :
    ((contacts M).card=1 ∧ (contacts N).card=0) ∨
    ((contacts M).card=2 ∧ (contacts N).card=1) ∨
    ((contacts M).card=3 ∧ (contacts N).card=2) := by
  have t : contacts M ⊆ (inside M).filter (fun F => F.card=5) := by
    intro F m;obtain ⟨g,r,_⟩ := mem_filter.mp m;exact mem_filter.mpr ⟨g,r⟩
  have q := card_le_card t
  rw [h.count] at q
  have e := s.contactsDrop l
  omega
end Cut2
end Bisect

end

section
/- QuadCount -/
open Peel
namespace Census
def count (n a : ℕ) := ((n+1)*(n+2)+2*a*(n-a))/6

theorem symm {a n : ℕ} (ha : a ≤ n) : count n (n-a)=count n a := by
  unfold count;rw [Nat.sub_sub_self ha];congr 1;ring

theorem stepCount {n a : ℕ} (h : 0 < n) (l : 2*a ≤ n) :
    count n a = n + count (down n a) (a-1) := by
  unfold count down
  split
  · subst a
    by_cases s : 3 ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le s
      simp only [Nat.add_sub_cancel_left,Nat.zero_sub,Nat.mul_zero,zero_mul,add_zero]
      rw [show (3+m+1)*(3+m+2)=(m+1)*(m+2)+6*(3+m) by ring];omega
    rcases (show n=1 ∨ n=2 by omega) with rfl|rfl <;> decide
  · cases a with
    | zero => contradiction
    | succ a =>
      have r : 2 ≤ n := by omega
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le r
      have t : a ≤ m := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
      rw [show 2+(a+k)-(a+1)=k+1 by omega,Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
      rw [show (2+(a+k)+1)*(2+(a+k)+2)+2*(a+1)*(k+1)=
          (a+k+1)*(a+k+2)+2*a*k+6*(2+(a+k)) by ring]
      omega

theorem imbalance {n a : ℕ} (l : 2*a ≤ n) :
    count n a = (n+1)^2/4 - ((n-2*a)^2+3)/12 := by
  have eq : 2*((n+1)*(n+2)+2*a*(n-a)) + (n-2*a)^2 = 3*(n+1)^2+1 := by
    have t : a ≤ n := by omega
    zify [l,t];ring
  have sq : (n-2*a)^2%12=0 ∨ (n-2*a)^2%12=1 ∨
      (n-2*a)^2%12=4 ∨ (n-2*a)^2%12=9 := by
    generalize n-2*a=z
    simp only [Nat.pow_mod z 2 12]
    generalize h : z%12=r
    have : r<12 := h ▸ Nat.mod_lt z (by decide)
    exact (show ∀ i : Fin 12, i.val^2%12=0 ∨ i.val^2%12=1 ∨ i.val^2%12=4 ∨ i.val^2%12=9 by decide) ⟨r,this⟩
  have t : (n+1)^2%4=0 ∨ (n+1)^2%4=1 := by
    rw [Nat.pow_mod]
    generalize h : (n+1)%4=r
    have : r<4 := h ▸ Nat.mod_lt _ (by decide)
    exact (show ∀ i : Fin 4, i.val^2%4=0 ∨ i.val^2%4=1 by decide) ⟨r,this⟩
  unfold count
  omega
end Census

end

section
/- PathCount -/
open Peel
namespace Census
noncomputable def width (n : ℕ) (b : Prop) : ℕ := by
  classical exact if b then min n (n/2+1) else n

def stopIso (n : ℕ) (b : Prop) : Stop n b ≃ Fin (width n b) where
  toFun x := ⟨x.val,by have := x.property;unfold width;split <;> grind⟩
  invFun x := ⟨x.val,by have := x.isLt;unfold width at this;split at this <;> grind⟩
  left_inv x := rfl
  right_inv x := rfl

noncomputable def cost (n a : ℕ) (b : Prop) : ℕ :=
  if _h : n=0 then 0 else width n b + cost (down n a) (a-1) b
termination_by n
decreasing_by exact less (by omega)

theorem paths (n a : ℕ) (b : Prop) (l : 2*a ≤ n) :
    Finite (All n a b) ∧ Nat.card (All n a b)=cost n a b := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rw [cost]
    split
    · subst n
      have : IsEmpty (All 0 a b) := ⟨fun x => by
        have h := x.property;unfold Fits at h;omega⟩
      exact ⟨inferInstance,by simp⟩
    · have pos : 0 < n := by omega
      have ha : 2*(a-1) ≤ down n a := by unfold down;split <;> omega
      obtain ⟨inst,t⟩ := ih _ (less (a:=a) pos) _ ha
      let e := (start n a b l).symm.trans (Equiv.sumCongr (stopIso n b) (move n a b))
      refine ⟨Finite.of_equiv _ e.symm,?_⟩
      rw [Nat.card_congr e,Nat.card_sum,t,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem raw (n a : ℕ) (l : 2*a ≤ n) : cost n a False=count n a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rw [cost];split
    · subst n;have : a=0 := by omega
      subst a;rfl
    have pos : 0 < n := by omega
    rw [stepCount pos l,ih _ (less (a:=a) pos) _ (by unfold down;split <;> omega)]
    simp [width]

theorem pathQuadratic (n a : ℕ) (l : 2*a ≤ n) : Nat.card (All n a False)=
    (n+1)^2/4-((n-2*a)^2+3)/12 :=
  (paths n a False l).2.trans ((raw n a l).trans (imbalance l))

def cornerFix (n : ℕ) := (n+1)/2 + (if n%2=0 then 1 else 0) - (if n%3=0 then 1 else 0)
def fixed (n a : ℕ) := if a=0 then cornerFix n else n

theorem axisCount (n a : ℕ) (h : axis n a) :
    2*cost n a True=count n a+fixed n a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have l : 2*a ≤ n := by unfold axis at h;omega
    rw [cost];split
    · subst n;have : a=0 := by omega
      subst a;rfl
    have p : 0 < n := by omega
    have j := ih _ (less (a:=a) p) (a-1) (by unfold axis down at *;split <;> omega)
    rw [stepCount p l]
    simp only [width,if_true,fixed,cornerFix,down] at j ⊢
    unfold axis at h
    split_ifs at * <;> omega
end Census

end

section
/- FoldCount -/
open Peel
namespace Census
section
variable {X : Type} (f : X → X) (K : X → Prop) (iv : Function.Involutive f)
  (rule : ∀ x, K (f x) ↔ ¬ K x ∨ f x=x)
include rule in
theorem both (x : X) : (K x ∧ K (f x)) ↔ f x=x := by
  rw [rule]
  constructor
  · rintro ⟨h,t⟩;exact t.resolve_left (not_not.mpr h)
  intro e;have r := rule x;rw [e] at r
  exact ⟨r.mpr (.inr rfl),.inr e⟩

include iv rule in
noncomputable def orbitIso : Quot (fun x y => f x=y) ≃ Subtype K := by
  classical
  let g (x : X) : Subtype K := if h : K x then ⟨x,h⟩ else ⟨f x,(rule x).mpr (.inl h)⟩
  apply folded _ g Subtype.val
  · rintro x _ rfl;apply Subtype.ext
    have r := rule x
    simp only [g];split_ifs <;> simp_all [iv x] <;> grind
  · intro x;simp only [g];split <;> simp
  · intro x;apply Subtype.ext;simp [g,x.property]

include iv rule in
theorem fixedSum [Finite X] :
    2*Nat.card (Subtype K)=Nat.card X + Nat.card {x // f x=x} := by
  classical
  let q (x : X) := f x=x
  let g : X ≃ X := ⟨f,f,iv,iv⟩
  have t := Nat.card_congr (Equiv.sumCompl K)
  have u := Nat.card_congr (Equiv.sumCompl (fun x : Subtype K => q x.val))
  let A : {x : Subtype K // q x.val} ≃ Subtype q :=
    Equiv.subtypeSubtypeEquivSubtype (fun {x} h => ((both f K rule x).mpr h).1)
  let B : {x : Subtype K // ¬ q x.val} ≃ {x // ¬ K x} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter K (fun x => ¬ q x)).trans
      (Equiv.subtypeEquiv g (by intro x;change K x ∧ ¬ f x=x ↔ ¬K (f x);rw [rule];tauto))
  rw [Nat.card_sum] at t
  rw [Nat.card_sum,Nat.card_congr A,Nat.card_congr B] at u
  change 2*Nat.card (Subtype K)=Nat.card X + Nat.card (Subtype q)
  rw [←t,←u];ring
end

def rev (m y : ℕ) := if y=0 then 0 else m-y
variable {n a : ℕ}
def reflect (x : All n a False) : All n a False :=
  ⟨{x.val with y:=rev x.val.m x.val.y},by
    have h:=x.property;simp only [Fits,rev] at *;split <;> grind⟩
theorem reflInv : Function.Involutive (@reflect n a) := by
  rintro ⟨⟨h,t,m,r,y⟩,g⟩
  apply Subtype.ext
  have gy : y < m := g.2.2.2.2.1
  change Fits n a False ⟨h,t,m,r,y⟩ at g
  simp only [reflect,rev,Fits] at *
  split_ifs <;> grind
def low (x : All n a False) := 2*x.val.y ≤ x.val.m
theorem fixedIff (x : All n a False) :
    reflect x=x ↔ x.val.y=0 ∨ 2*x.val.y=x.val.m := by
  obtain ⟨⟨h,t,m,r,y⟩,g⟩ := x
  rw [Subtype.ext_iff];simp only [Fits,reflect,rev,Path.mk.injEq] at *
  split <;> grind
theorem chooseLow (x : All n a False) : low (reflect x) ↔ ¬low x ∨ reflect x=x := by
  have g := x.property
  rw [fixedIff];simp only [low,reflect,rev,Fits] at *;split <;> omega
def lowIso (n a : ℕ) : {x : All n a False // low x} ≃ All n a True where
  toFun x := ⟨x.val.val,by have h:=x.val.property;have v:=x.property;unfold low at v;unfold Fits at *;grind⟩
  invFun x := ⟨⟨x.val,by have h:=x.property;unfold Fits at *;grind⟩,x.property.2.2.2.2.2 trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem axisFixed (h : axis n a) :
    Nat.card {x : All n a False // reflect x=x}=fixed n a := by
  have l : 2*a ≤ n := by unfold axis at h;omega
  obtain ⟨i,j⟩ := paths n a False l
  have t := fixedSum reflect low reflInv (@chooseLow n a)
  rw [Nat.card_congr (lowIso n a),(paths n a True l).2,j,raw n a l,axisCount n a h] at t
  exact (Nat.add_left_cancel t).symm
end Census

end

section
/- PairsCount -/
open Peel
namespace Census
variable {n : ℕ}
def turnPair (x : Ordered n) : Ordered n :=
  ⟨Peel.swap n x.val,by have h:=x.property;unfold Peel.swap;split <;> grind⟩
theorem pairInv : Function.Involutive (@turnPair n) := by
  intro x;apply Subtype.ext
  have h := x.property
  simp only [turnPair,Peel.swap]
  split_ifs <;> grind
theorem pairFixedIff (x : Ordered n) :
    turnPair x=x ↔ (x.val.1=0 ∧ 2*x.val.2=n) ∨ (0 < x.val.1 ∧ x.val.1+x.val.2=n) := by
  have h:=x.property
  rw [Subtype.ext_iff];simp only [turnPair,Peel.swap]
  split <;> grind
def pairFixIso (n : ℕ) : {x : Ordered n // turnPair x=x} ≃ Fin (n/2) where
  toFun x := ⟨(if x.val.val.1=0 then x.val.val.2 else x.val.val.1)-1,by
    have g := (pairFixedIff _).mp x.property
    have h := x.val.property
    split <;> omega⟩
  invFun i := ⟨⟨(if 2*(i.val+1)=n then 0 else i.val+1,n-(i.val+1)),by
    have := i.isLt;split <;> simp <;> omega⟩,by
    rw [pairFixedIff];have := i.isLt;split <;> simp <;> omega⟩
  left_inv x := by
    have g := (pairFixedIff _).mp x.property
    have h := x.val.property
    apply Subtype.ext;apply Subtype.ext;apply Prod.ext <;> dsimp <;> split_ifs <;> omega
  right_inv i := by
    apply Fin.ext;have := i.isLt;dsimp;split_ifs <;> first | contradiction | omega
theorem pairFixedCount (n : ℕ) :
    Nat.card {x : Ordered n // turnPair x=x}=n/2 := by
  rw [Nat.card_congr (pairFixIso n),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem pairUnique (x y : Ordered n) : choosePair n x=choosePair n y ↔
    x=y ∨ turnPair x=y := by
  constructor
  · intro h
    have u (z : Ordered n) : forgetPair n (choosePair n z)=z ∨
        forgetPair n (choosePair n z)=turnPair z := by
      simp only [forgetPair,choosePair,turnPair,Subtype.ext_iff];split <;> simp
    have a := u x
    rw [h] at a
    have b := u y
    have c := @pairInv n x
    have d := @pairInv n y
    grind
  · rintro (rfl|rfl)
    · rfl
    apply Subtype.ext
    have t:=x.property
    simp only [choosePair,turnPair,ok,Peel.swap]
    split_ifs <;> grind

def triFlip (x : Fin n) : Fin n := ⟨rev n x.val,by have := x.isLt;unfold rev;split <;> omega⟩
theorem triInv : Function.Involutive (@triFlip n) := by
  intro x;apply Fin.ext;have := x.isLt;simp only [triFlip,rev];split_ifs <;> omega
theorem triRule (x : Fin n) : 2*(triFlip x).val ≤ n ↔ ¬2*x.val ≤ n ∨ triFlip x=x := by
  rw [Fin.ext_iff];have := x.isLt;simp only [triFlip,rev];split <;> omega
def triLow (n : ℕ) : {x : Fin n // 2*x.val ≤ n} ≃ Stop n True where
  toFun x := ⟨x.val.val,x.val.isLt,fun _ => x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2 trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem triFixed (h : 0 < n) : Nat.card {x : Fin n // triFlip x=x}=1+(if n%2=0 then 1 else 0) := by
  have g := fixedSum triFlip (fun x : Fin n => 2*x.val ≤ n) triInv triRule
  rw [Nat.card_congr (triLow n),Nat.card_congr (stopIso n True),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_fin] at g
  simp only [width,if_true] at g;split <;> omega
end Census

end

section
/- SoleCount -/
open Peel
namespace Census
variable {n a : ℕ}
def flipMore (x : More n a False) : More n a False :=
  ⟨(reflect (n:=n) (a:=a) ⟨x.val,x.property.1⟩).val,
   (reflect (n:=n) (a:=a) ⟨x.val,x.property.1⟩).property,x.property.2⟩
theorem moreInv : Function.Involutive (@flipMore n a) :=
  fun x => Subtype.ext (congrArg (fun z : All n a False => z.val) (reflInv (n:=n) (a:=a) ⟨x.val,x.property.1⟩))
theorem soleFixed (h : axis n a) :
    Nat.card {x : More n a False // flipMore x=x}=fixed (down n a) (a-1) := by
  have t : axis (down n a) (a-1) := by unfold axis down at *;split <;> omega
  rw [←axisFixed t]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (move n a False)
  intro x
  rw [←(move n a False).apply_eq_iff_eq]
  have eq : move n a False (flipMore x)=reflect (move n a False x) := by
    apply Subtype.ext
    change pop a (flipMore x).val=_
    simp only [pop,flipMore,reflect,move,Equiv.coe_fn_mk];split <;> rfl
  rw [eq]

/-- A direction bit is available only off the axis. -/
abbrev Dir (n a : ℕ) := {z : Bool // axis n a → z=false}
abbrev Side (n a : ℕ) := Dir n a × More n a False
noncomputable def switch (x : Side n a) : Side n a := by
  classical exact (⟨if axis n a then false else !x.1.val,by intro h;simp [h]⟩,flipMore x.2)
theorem switchInv : Function.Involutive (@switch n a) := by
  intro x
  apply Prod.ext
  · apply Subtype.ext
    have h := x.1.property
    simp only [switch]
    split <;> simp_all
  · exact moreInv _
def normal (x : Side n a) := x.1.val=false ∧ (axis n a → 2*x.2.val.y ≤ x.2.val.m)
theorem switchRule (x : Side n a) : normal (switch x) ↔ ¬normal x ∨ switch x=x := by
  have r := x.1.property
  have t := chooseLow (n:=n) (a:=a) ⟨x.2.val,x.2.property.1⟩
  by_cases h : axis n a
  · simp only [normal,switch,Prod.ext_iff,Subtype.ext_iff, h,
      true_implies,true_and,r h] at *
    simpa [low,flipMore,Subtype.ext_iff] using t
  · simp [normal,switch,h,Prod.ext_iff,Subtype.ext_iff]

def sideIso (n a : ℕ) : Subtype (@normal n a) ≃ More n a (axis n a) where
  toFun x := ⟨x.val.2.val,by
    have g := x.val.2.property;have v:=x.property.2
    unfold Fits at *;grind⟩
  invFun x := ⟨(⟨false,fun _ => rfl⟩,⟨x.val,by have g:=x.property;unfold Fits at *;grind⟩),
    rfl,x.property.1.2.2.2.2.2⟩
  left_inv x := Subtype.ext (Prod.ext (Subtype.ext x.property.1.symm) rfl)
  right_inv _ := rfl

noncomputable def sideQuot (n a : ℕ) :
    Quot (fun x y : Side n a => switch x=y) ≃ More n a (axis n a) :=
  (orbitIso switch normal switchInv switchRule).trans (sideIso n a)
end Census

end

section
/- GlobalCount -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Eight PowerSeries
abbrev Oriented (n : ℕ) := Fin n ⊕ Ordered n ⊕ (Σ i : Site n, Side n i.val)
variable {n : ℕ}
noncomputable def mirror : Oriented n → Oriented n
  | .inl x => .inl (triFlip x)
  | .inr (.inl x) => .inr (.inl (turnPair x))
  | .inr (.inr ⟨i,x⟩) => .inr (.inr ⟨i,switch x⟩)
theorem invol : Function.Involutive (@mirror n) := by
  rintro (x|x|⟨i,x⟩)
  · exact congrArg Sum.inl (triInv x)
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) (pairInv x)
  · simp only [mirror,switchInv x]
def keep : Oriented n → Prop
  | .inl x => 2*x.val ≤ n
  | .inr (.inl x) => ok n x.val
  | .inr (.inr ⟨_,x⟩) => normal x
theorem mirrorRule (x : Oriented n) : keep (mirror x) ↔ ¬keep x ∨ mirror x=x := by
  rcases x with x|x|⟨i,x⟩
  · simpa [mirror,keep] using triRule x
  · have g := x.property
    simp only [mirror,keep,ok,turnPair,Peel.swap,Sum.inr.injEq,Sum.inl.injEq,Subtype.ext_iff]
    split_ifs <;> grind
  · simpa [mirror,keep] using switchRule x
def toParts : Subtype (@keep n) → Parts n
  | ⟨.inl x,h⟩ => .inl (triLow n ⟨x,h⟩)
  | ⟨.inr (.inl x),h⟩ => .inr (.inl ⟨x.val,x.property.1,x.property.2,h⟩)
  | ⟨.inr (.inr ⟨i,x⟩),h⟩ => .inr (.inr ⟨i,sideIso n i.val ⟨x,h⟩⟩)
def fromParts : Parts n → Subtype (@keep n)
  | .inl x => ⟨.inl (forgetY n True x),x.property.2 trivial⟩
  | .inr (.inl x) => ⟨.inr (.inl (forgetPair n x)),x.property.2.2⟩
  | .inr (.inr ⟨i,x⟩) => ⟨.inr (.inr ⟨i,((sideIso n i.val).symm x).val⟩),
      ((sideIso n i.val).symm x).property⟩
def canonical (n : ℕ) : Subtype (@keep n) ≃ Parts n where
  toFun := toParts
  invFun := fromParts
  left_inv := by
    rintro ⟨(x|x|⟨i,x⟩),h⟩
    · rfl
    · rfl
    · apply Subtype.ext
      exact congrArg (fun z : Subtype (@normal n i.val) =>
        (Sum.inr (Sum.inr ⟨i,z.val⟩) : Oriented n)) ((sideIso n i.val).symm_apply_apply ⟨x,h⟩)
  right_inv := by
    rintro (x|x|⟨i,x⟩) <;> rfl

noncomputable def terminalOrbit (n : ℕ) :
    Quot (fun x y : Oriented n => mirror x=y) ≃ Terminal n :=
  (orbitIso mirror keep invol mirrorRule).trans ((canonical n).trans (finish n))

theorem fromOriented
    (g : ∀ n, 0 < n → Nonempty (Classes (boundary n) ≃ Quot (fun x y : Oriented n => mirror x=y))) :
    (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X :=
  terminal_reduction fun n h => ⟨(g n h).some.trans (terminalOrbit n)⟩

theorem quadLaw {Q : Quad} (L : Rows Q) (C : Chart Q) (n a : ℕ) (l : 2*a ≤ n) :
    Finite (Q (n-a) a n n False) ∧
    Nat.card (Q (n-a) a n n False)=(n+1)^2/4-((n-2*a)^2+3)/12 := by
  obtain ⟨e⟩ := allPaths L C n a False ⟨l,False.elim⟩
  have := (paths n a False l).1
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans (pathQuadratic n a l)⟩
end Census

end

section
/- Balances -/
open Peel
namespace Census
abbrev Hex := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
abbrev Pent := ℕ → ℕ → ℕ → ℕ → ℕ → Prop
abbrev Four := ℕ → ℕ → ℕ → ℕ → Prop
def flat (a b c d e f : ℕ) := a+f=c+d ∧ b+c=e+f
structure HexRules (H : Hex) : Prop where
  rot : ∀ {a b c d e f}, H a b c d e f → H b c d e f a
  row : ∀ {a b c d e f}, H a b c d e f → 0 < a → 0 < c → H (a-1) (b+1) (c-1) d e f
  long : ∀ {a d e f}, H a 0 0 d e f → 0 < a → 0 < d ∧ H (a-1) 0 0 (d-1) e f

variable {H : Hex} {P : Pent} {Q : Four}
theorem balance (L : HexRules H) {a b c d e f : ℕ} (g : H a b c d e f) :
    flat a b c d e f := by
  generalize t : a+b+c+d+e+f=n
  induction n using Nat.strong_induction_on generalizing a b c d e f with
  | h n ih =>
    have localStep {u v w x y z : ℕ} (h : H u v w x y z) (s : u+v+w+x+y+z=n)
        (bad : ¬flat u v w x y z) : 0 < u → 0 < v ∧ w=0 := by
      intro i
      have zero : w=0 := by
        by_contra k
        have j := ih _ (by omega : u-1+(v+1)+(w-1)+x+y+z < n) (L.row h i (by omega)) rfl
        unfold flat at *;omega
      subst w
      refine ⟨?_,rfl⟩
      by_contra p
      have : v=0 := by omega
      subst v
      obtain ⟨r,q⟩ := L.long h i
      have j := ih _ (by omega : u-1+0+0+(x-1)+y+z < n) q rfl
      unfold flat at *;omega
    by_contra bad
    have g1 := L.rot g
    have g2 := L.rot g1
    have g3 := L.rot g2
    have g4 := L.rot g3
    have g5 := L.rot g4
    unfold flat at bad
    have j0 := localStep g t bad
    have j1 := localStep g1 (by omega) (by unfold flat;omega)
    have j2 := localStep g2 (by omega) (by unfold flat;omega)
    have j3 := localStep g3 (by omega) (by unfold flat;omega)
    have j4 := localStep g4 (by omega) (by unfold flat;omega)
    have j5 := localStep g5 (by omega) (by unfold flat;omega)
    omega

structure PentRules (H : Hex) (P : Pent) : Prop where
  rot : ∀ {a b c d e}, P a b c d e → P b c d e a
  row : ∀ {a b c d e}, P a b c d e → 0 < a → 0 < c →
    (∃ i j, i+j=b ∧ H a i j c d e) ∨ P (a-1) (b+1) (c-1) d e
  long : ∀ {a d e}, P a 0 0 d e → 0 < a → 0 < d ∧ P (a-1) 0 0 (d-1) e
  back : ∀ {a b c}, P a b c 0 0 → 0 < a → 0 < c ∧ P (a-1) b (c-1) 0 0

theorem inequality (L : HexRules H) (R : PentRules H P)
    {a b c d e : ℕ} (g : P a b c d e) : a ≤ c+d := by
  generalize t : a+b+c+d+e=n
  induction n using Nat.strong_induction_on generalizing a b c d e with
  | h n ih =>
    by_contra v
    have pos : 0 < a := by omega
    by_cases y : b=0
    · subst b
      by_cases z : c=0
      · subst c
        obtain ⟨w,u⟩ := R.long g pos
        have j := ih _ (by omega : a-1+0+0+(d-1)+e < n) u rfl
        omega
      rcases R.row g pos (by omega) with ⟨i,j,r,u⟩|u
      · have k := balance L u;unfold flat at k;omega
      have j := ih _ (by omega : a-1+(0+1)+(c-1)+d+e < n) u rfl
      omega
    by_cases w : e=0
    · subst e
      by_cases z : d=0
      · subst d
        obtain ⟨q,u⟩ := R.back g pos
        have j := ih _ (by omega : a-1+b+(c-1)+0+0 < n) u rfl
        omega
      rcases R.row (R.rot (R.rot (R.rot g))) (by omega) pos with ⟨i,j,r,u⟩|u
      · have k := balance L u;unfold flat at k;omega
      have j := ih _ (by omega : a-1+b+c+(d-1)+1 < n) (R.rot (R.rot u)) rfl
      omega
    rcases R.row (R.rot (R.rot (R.rot (R.rot g)))) (by omega) (by omega) with ⟨i,j,r,u⟩|u
    · have k := balance L u;unfold flat at k;omega
    have j := ih _ (by omega : a+1+(b-1)+c+d+(e-1) < n) (R.rot u) rfl
    omega
end Census

end

section
/- CleanRows -/
open Peel
namespace Census
variable {H : Hex} {P : Pent} {Q : Quad}
def bare (P : Pent) (a b c d : ℕ) := ∀ i j, i+j=a → ¬P i j b c d
theorem bound (L : HexRules H) (R : PentRules H P)
    {i j b c d : ℕ} (g : P i j b c d) : c ≤ i+j ∧ b ≤ d+i ∧ d ≤ j+b := by
  have t := R.rot (R.rot g)
  exact ⟨inequality L R (R.rot t),inequality L R t,inequality L R (R.rot (R.rot t))⟩

theorem forced (L : HexRules H) (R : PentRules H P) {a b c d : ℕ}
    (h : a < c ∨ a+b < d ∨ a+d < b) : bare P a b c d := by
  intro i j v g;have := bound L R g;omega

theorem markedHex (L : HexRules H) (R : PentRules H P)
    {j k n : ℕ} (e : j+k=n) (h : 0 < n) : ¬P j 0 k n n := by
  intro g
  have := bound L R g
  omega

theorem multiOrder (L : HexRules H) (R : PentRules H P)
    {n i j : ℕ} (hi : i < n) (hj : j < n) (g : P i (n-i) j (n-j) n) : i ≤ j := by
  have := bound L R g;omega
theorem splitTwice (L : HexRules H) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ¬H i 0 (n-i) j (n-j) n ∧ ¬H i (n-i) j 0 (n-j) n := by
  constructor <;> intro g <;> have t := balance L g <;> unfold flat at t <;> omega
theorem triple (L : HexRules H) {n i j k : ℕ} (_hi : i < n) (hj : j < n) (hk : k < n)
    (g : H i (n-i) j (n-j) k (n-k)) : i=j ∧ j=k := by
  have t := balance L g;unfold flat at t;omega

structure RowMoves (P : Pent) (Q : Quad) where
  adjacent : ∀ m s b, Q m 0 0 s b → Nonempty (Q 0 0 s m b)
  zero : ∀ m s b, Q 0 0 m s b → 0 < m ∧ 0 < s ∧ Nonempty (Q 0 0 (m-1) (s-1) b)
  right : ∀ a c d b, 0 < a → 0 < c → (b → a=c) → bare P 0 c d a →
    Q a 0 c d b ≃ Q (a-1) 1 (c-1) d b
  left : ∀ a c d b, 0 < d → (b → a=0 ∧ c=0) → bare P a 1 c d →
    Q a 1 c d b ≃ Q (a+1) 0 c (d-1) b
  two : ∀ a c d b, 0 < a → 0 < c → 0 < d → (b → a=c) →
    bare P a c d d → bare P c d d a → Q a c d d b ≃ Q a c (d-1) (d-1) b
  three : ∀ a d b, 0 < a → 2 < d → bare P a 1 a d → bare P 1 a d a → bare P a d a 1 →
    Q a 1 a d b ≃ Q a 0 a (d-2) b

theorem noZeros (T : RowMoves P Q) (m s : ℕ) (b : Prop) : IsEmpty (Q 0 0 m s b) := by
  induction m generalizing s with
  | zero => exact ⟨fun x => (Nat.lt_irrefl _ (T.zero _ _ _ x).1)⟩
  | succ m ih =>
    constructor;intro x
    obtain ⟨y⟩ := (T.zero _ _ _ x).2.2
    exact (ih _).false y

def rows (L : HexRules H) (R : PentRules H P) (T : RowMoves P Q) : Rows Q where
  zeros := noZeros T
  tiny s b h := by
    constructor;intro x
    let y := T.right 1 1 s b (by omega) (by omega) (by omega) (forced L R (by omega)) x
    let z := T.left 0 0 s b (by omega) (by simp) (forced L R (by omega)) y
    obtain ⟨w⟩ := T.adjacent 1 (s-1) b z
    exact (noZeros T _ _ _).false w
  parallel u v s b hu hv hs sym := by
    by_cases t : v=0
    · subst v
      let e := (T.right u s s b hu (by omega) (by intro j;have := sym j;omega) (forced L R (by omega))).trans
        (T.left (u-1) (s-1) s b (by omega) (by intro j;have := sym j;omega) (forced L R (by omega)))
      rw [Nat.sub_add_cancel hu] at e
      exact e
    exact T.two u v s b hu (by omega) (by omega) sym
      (forced L R (by omega)) (forced L R (by omega))
  center t s b h g := T.right t t s b (by omega) (by omega) (by omega) (forced L R (by omega))
  arms t s b h g := T.three (t-1) s b (by omega) (by omega)
    (forced L R (by omega)) (forced L R (by omega)) (forced L R (by omega))
end Census

end

section
/- Indexed -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def At (M : MapData) (a : D M) (j : ℕ) (w : List ℕ) :=
  ∃ x ∈ outside M, ((face M)^(2*j)) x=a ∧ boundaryWord M x=w
def quad (j k : ℕ) := side j ++ side k ++ side (j+k) ++ side (j+k)
theorem len (j : ℕ) : (side j).length=2*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : side (j+1)=side j ++ [2,3] := by simp [side,List.replicate_succ']
    rw [e,List.length_append,ih];simp;omega
theorem before (s : Cut2 M N a b) {k : ℕ} (o : x ∈ outside M) (m : ((face M)^k) x=a)
    (l : k<(outside M).card) : ((face N)^k) (s.i x)=s.i a := by
  have out (j : ℕ) : ((face M)^j) x≠b := fun e =>
    s.inn (e ▸ (show ((face M)^j) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o))))
  have pre (j : ℕ) (g : j ≤ k) : ((face N)^j) (s.i x)=s.i (((face M)^j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,ih (by omega),
        s.plain _ (fun e => powersDistinct o (by omega : k < (outside M).card)
          (by omega : j < k) (e.trans m.symm)) (out j)]
  rw [pre k le_rfl,m]

theorem undoWord (s : Cut2 M N a b) (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord N (s.i x)=quad j k) : boundaryWord M x=boundary (j+k) := by
  let w := side (j+k) ++ side (j+k)
  have t : boundaryWord N (s.i x)=side j ++ [2] ++ (pairs k ++ w) := by
    rw [u];simp [w,quad,side,pairs]
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,s.perimeter,List.length_append,
    List.length_append,len,List.length_singleton] at l
  have l' : (outside M).card=2*j+1+(pairs k ++ w).length := by omega
  rw [s.insertWord o m l'] at t
  have r : (readAt (levels M x) 0 (2*j+1)).length=(side j).length := by simp [readAt,len]
  have z := List.append_inj_left t (by simp [r])
  have y := List.append_inj_right t (by simp [r])
  rw [fullRead,l',splitRead,Nat.zero_add,List.append_inj_left z r,y]
  simp only [boundary,w,pairs,side,List.replicate_add,List.flatten_append,List.cons_append,
    List.append_assoc]

theorem iffWord (s : Cut2 M N a b) :
    At M a j (boundary (j+k)) ↔ At N (s.i a) j (quad j k) := by
  constructor
  · rintro ⟨x,o,m,u⟩
    have l := congrArg List.length u
    simp only [boundaryWord,boundary,List.length_map,List.length_range,List.length_append,len] at l
    exact ⟨s.i x,s.rim.mpr o,before s o m (by omega),s.triangle o m u⟩
  · rintro ⟨y,p,v,u⟩
    let x := ((face M)^(2*j)).symm a
    have e : ((face M)^(2*j)) x=a := Equiv.apply_symm_apply _ _
    have o : x ∈ outside M := by
      rw [outside,orb,←sameCycle_pow_right (n:=2*j),e];exact orb.mp s.out
    have l := congrArg List.length u
    simp only [boundaryWord,quad,List.length_map,List.length_range,List.length_append,len,s.perimeter] at l
    have r := ((face N)^(2*j)).injective ((before s o e (by omega)).trans v.symm)
    exact ⟨x,o,e,undoWord s o e (r.symm ▸ u)⟩
end Census

end

section
/- RealQuad -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def Real5 (a b c d e : ℕ) :=
  ∃ (M : MapData) (x : D M), Proper 1 M ∧ x ∈ outside M ∧
    boundaryWord M x=side a ++ side b ++ side c ++ side d ++ side e
def Real6 (a b c d e f : ℕ) :=
  ∃ (M : MapData) (x : D M), Proper 0 M ∧ x ∈ outside M ∧
    boundaryWord M x=side a ++ side b ++ side c ++ side d ++ side e ++ side f

def TriAt (j k : ℕ) (z : Mark) :=
  Proper 3 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (boundary (j+k)) ∧ (orbit (face z.map) (z.map.flip z.dart)).card=5
def QuadAt (j k : ℕ) (z : Mark) :=
  Proper 2 z.map ∧ z.dart ∈ outside z.map ∧ At z.map z.dart j (quad j k)

theorem forceReal (g : Proper 2 M) (o : a ∈ outside M)
    (w : At M a j (quad j k)) (no : ¬Real5 j 0 k (j+k) (j+k)) : six M a := by
  have t := (interior _ _).mpr (Disk.Output.otherFace g.basic o)
  rcases g.sizes _ t with l|l
  · exfalso;apply no
    obtain ⟨x,r,e,u⟩ := w
    obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
    refine ⟨N,s.i x,s.promote g l,s.rim.mpr r,?_⟩
    have b : boundaryWord M x=side (j+0) ++ (side k ++ side (j+k) ++ side (j+k)) := by
      rw [u];simp [quad,List.append_assoc]
    rw [s.splitSide r e b];simp only [List.append_assoc]
  exact l

theorem eligible {z : Mark} (g : QuadAt j k z) (n : 0 < j+k)
    (no : ¬Real5 j 0 k (j+k) (j+k)) : Six 2 z := by
  obtain ⟨h,o,r⟩ := g
  have hex := forceReal h o r no
  obtain ⟨x,_,m,u⟩ := r
  have l := congrArg List.length u
  simp only [boundaryWord,quad,List.length_map,List.length_range,List.length_append,len] at l
  have v : ∃ w, boundaryWord z.map x=side j ++ (2::2::w) := by
    rw [u];cases k <;> simp [quad,side,List.replicate_succ,List.append_assoc]
  obtain ⟨_,v⟩ := v
  have f := atWord x (2*j+1) (by omega)
  have t := atWord x (2*j+1+1) (by omega)
  rw [v,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply,m] at f
  rw [v,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,
    pow_succ',mul_apply,pow_succ',mul_apply,m] at t
  exact ⟨h,o,hex,by omega,(Option.some.inj f.symm),.inr (Option.some.inj t.symm)⟩

theorem realForward {z : Mark} (h : TriAt j k z) : ∃ y, QuadAt j k y ∧ Link z y := by
  obtain ⟨g,o,w,t⟩ := h
  obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
  exact ⟨⟨N,s.i z.dart⟩,⟨s.promote g t,s.mark,(iffWord s).mp w⟩,s,rfl⟩
theorem realBack {z : Mark} (h : QuadAt j k z) (n : 0 < j+k)
    (no : ¬Real5 j 0 k (j+k) (j+k)) : ∃ x, TriAt j k x ∧ Link x z := by
  obtain ⟨x,⟨g,o,t,_⟩,s,m⟩ := Bisect.back _ (eligible h n no)
  have v := h.2.2
  rw [←m] at v
  exact ⟨x,⟨g,o,(iffWord s).mpr v,t⟩,s,m⟩
end Census

end

section
/- RealLink -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
theorem markedCompat {x y z w : Mark} (h : Link x y) (g : Link z w) :
    SameMarked x.map z.map x.dart z.dart ↔ SameMarked y.map w.map y.dart w.dart := by
  simpa [Bisect.BisectionRel] using Bisect.compat false h g
noncomputable def actualSplit (n : 0 < j+k) (no : ¬Real5 j 0 k (j+k) (j+k)) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) := by
  let A := TriAt j k
  let B := QuadAt j k
  let a := rel A
  let b := rel B
  have f (x : Subtype A) : ∃ y : Subtype B, Link x.val y.val := by
    obtain ⟨y,t,u⟩ := realForward x.property
    exact ⟨⟨y,t⟩,u⟩
  have g (y : Subtype B) : ∃ x : Subtype A, Link x.val y.val := by
    obtain ⟨x,t,u⟩ := realBack y.property n no
    exact ⟨⟨x,t⟩,u⟩
  let F (x : Subtype A) := (f x).choose
  let G (y : Subtype B) := (g y).choose
  have h (x : Subtype A) : Link x.val (F x).val := (f x).choose_spec
  have j (y : Subtype B) : Link (G y).val y.val := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk b (F x)) (fun x y e =>
    Quot.sound ((markedCompat (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk a (G y)) (fun x y e =>
    Quot.sound ((markedCompat (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=a) (a:=G (F u)) (b:=u)
      ((markedCompat (j (F u)) (h u)).mpr (sameSelf (F u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=b) (a:=F (G u)) (b:=u)
      ((markedCompat (h (G u)) (j u)).mp (sameSelf (G u).val))

noncomputable def fromLocal (L : HexRules Real6) (R : PentRules Real6 Real5) (n : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) :=
  actualSplit n (markedHex L R rfl n)

theorem reduceToLocal {Q : Quad} (L : HexRules Real6) (R : PentRules Real6 Real5)
    (T : RowMoves Real5 Q) (C : Chart Q) (e : MarkedClasses (QuadAt j k) ≃ Q j k (j+k) (j+k) False)
    (n : 0 < j+k) (h : k ≤ j) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=(j+k+1)^2/4-((j-k)^2+3)/12 := by
  let f := (fromLocal L R n).trans e
  have t := quadLaw (rows L R T) C (j+k) k (by omega)
  rw [Nat.add_sub_cancel,show j+k-2*k=j-k by omega] at t
  have := t.1
  exact ⟨Finite.of_equiv _ f.symm,(Nat.card_congr f).trans t.2⟩
end Census

end

section
/- Minimal -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def StopLaw (Q : Quad) := ∀ (n a : ℕ), 0 < n → 2*a ≤ n →
  Nonempty (full Q n a False ≃ Fin n ⊕ outer Q n a False)

theorem orientedCount {Q : Quad} (L : Rows Q) (D : StopLaw Q) (n a : ℕ) (u : 2*a ≤ n) :
    Finite (full Q n a False) ∧ Nat.card (full Q n a False)=count n a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : n=0
    · subst n
      have e : a=0 := by omega
      subst a
      have : IsEmpty (full Q 0 0 False) := L.zeros _ _ _
      exact ⟨inferInstance,Nat.card_of_isEmpty⟩
    have t : 0 < n := by omega
    obtain ⟨e⟩ := D n a t u
    let f := e.trans (Equiv.sumCongr (Equiv.refl _) (shrink L n a False t ⟨u,False.elim⟩))
    obtain ⟨i,r⟩ := ih _ (less (a:=a) t) (a-1) (by unfold Peel.down;split <;> omega)
    refine ⟨Finite.of_equiv _ f.symm,?_⟩
    rw [Nat.card_congr f,Nat.card_sum,Nat.card_eq_fintype_card,Fintype.card_fin,r,stepCount t u]

theorem siteFormula {Q : Quad} (L : HexRules Real6) (R : PentRules Real6 Real5)
    (T : RowMoves Real5 Q) (D : StopLaw Q)
    (e : MarkedClasses (QuadAt j k) ≃ Q j k (j+k) (j+k) False)
    (n : 0 < j+k) (h : k ≤ j) :
    Finite (MarkedClasses (QuadAt j k)) ∧
    Nat.card (MarkedClasses (QuadAt j k))=(j+k+1)^2/4-((j-k)^2+3)/12 ∧
    Nat.card (MarkedClasses (TriAt j k))=count (j+k) k := by
  have t := orientedCount (rows L R T) D (j+k) k (by omega)
  unfold full at t;rw [Nat.add_sub_cancel] at t
  have := t.1
  have y := imbalance (n:=j+k) (a:=k) (by omega)
  rw [show j+k-2*k=j-k by omega] at y
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans (t.2.trans y),
    (Nat.card_congr ((fromLocal L R n).trans e)).trans t.2⟩

theorem duplicate {X : Type} (f : X → X) (iv : Function.Involutive f) (x y : X) :
    Quot.mk (fun a b => f a=b) x=Quot.mk (fun a b => f a=b) y ↔ x=y ∨ f x=y := by
  constructor
  · let F : Quot (fun a b => f a=b) → Prop :=
      Quot.lift (fun z => x=z ∨ f x=z) (by
        rintro z _ rfl
        apply propext
        have a := iv x
        have b := iv z
        grind)
    intro h
    have v : F (Quot.mk _ x) := .inl rfl
    rw [h] at v
    exact v
  · rintro (rfl|g)
    · rfl
    exact Quot.sound g

noncomputable def decode {n : ℕ} (x : Oriented n) : Eight.Terminal n :=
  terminalOrbit n (Quot.mk _ x)

theorem exactDuplicates {n : ℕ} (x y : Oriented n) :
    decode x=decode y ↔ x=y ∨ mirror x=y := by
  unfold decode;rw [Equiv.apply_eq_iff_eq];exact duplicate mirror invol x y

theorem noMissing {n : ℕ} : Function.Surjective (@decode n) := by
  intro y
  obtain ⟨z,rfl⟩ := (terminalOrbit n).surjective y
  exact Quot.inductionOn z (fun x => ⟨x,rfl⟩)
end Census

end

section
/- RotateWord -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
variable {p : ℕ} {u v : List ℕ}
def Fill (p : ℕ) (w : List ℕ) := ∃ M : MapData, ∃ x : D M,
    Proper p M ∧ x ∈ outside M ∧ boundaryWord M x=w
theorem rotate (h : Fill p (u ++ v)) : Fill p (v ++ u) := by
  obtain ⟨M,x,g,o,t⟩ := h
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,List.length_append] at l
  rw [fullRead,l,splitRead,Nat.zero_add] at t
  have b : (readAt (levels M x) 0 u.length).length=u.length := by simp [readAt]
  refine ⟨M,along M x u.length,g,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),?_⟩
  rw [fullRead,l,Nat.add_comm,splitRead,Nat.zero_add]
  apply congrArg₂ List.append
  · refine Eq.trans ?_ (List.append_inj_right t b);apply equalRead;intro r _;simp [levels,chain]
  · refine Eq.trans ?_ (List.append_inj_left t b);apply equalRead;intro r _
    simp only [levels,Nat.zero_add,chain,←Nat.add_assoc,←l]
    rw [←chain x (outside M).card r,lap o]

theorem rot5 {a b c d e : ℕ} (h : Real5 a b c d e) : Real5 b c d e a := by
  change Fill 1 _ at h ⊢
  simp only [List.append_assoc] at h
  have q := rotate h;simpa only [List.append_assoc] using q
theorem rot6 {a b c d e f : ℕ} (h : Real6 a b c d e f) : Real6 b c d e f a := by
  change Fill 0 _ at h ⊢
  simp only [List.append_assoc] at h
  have q := rotate h;simpa only [List.append_assoc] using q

def Clear (M : MapData) (x : D M) (b : ℕ) :=
  ∀ i ≤ b, six M (along M x (2*i))
theorem notClear {b : ℕ} (h : Proper p M) (g : x ∈ outside M)
    (t : boundaryWord M x=side b ++ v) (bad : ¬Clear M x b) :
    ∃ i j, i+j=b ∧ ∃ N : MapData, ∃ y : D N, ∃ z, p=z+1 ∧ Proper z N ∧ y ∈ outside N ∧
      boundaryWord N y=side i ++ side j ++ v := by
  unfold Clear at bad
  push Not at bad
  obtain ⟨i,m,e⟩ := bad
  let a := along M x (2*i)
  have o : a ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp g))
  have l := (interior _ _).mpr (Disk.Output.otherFace h.basic o)
  have f := (h.sizes _ l).resolve_right e
  have q : 0 < p := by
    rw [←h.count];exact card_pos.mpr ⟨_,mem_filter.mpr ⟨l,f⟩⟩
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  obtain ⟨N,⟨s⟩⟩ := Bisect.build h.basic o
  exact ⟨i,b-i,Nat.add_sub_of_le m,N,s.i x,z,rfl,s.promote h f,s.rim.mpr g,
    s.splitSide g rfl (by rw [Nat.add_sub_of_le m];exact t)⟩
end Census

end

section
/- LocalBridge -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def Tail (p : ℕ) (v : List ℕ) := ∃ w : List ℕ, w.length=p ∧ v=w.flatMap side
/-- The two local deletion statements needed for exclusion. -/
structure Deletions : Prop where
  one : ∀ {p a b c : ℕ} {v : List ℕ} {M : MapData} {x : D M}, p≤1 → Tail (3-p) v → 0 < a → 0 < c →
    Proper p M → x ∈ outside M → boundaryWord M x=side b ++ (side c ++ v ++ side a) →
    Clear M x b → Fill p (side (b+1) ++ (side (c-1) ++ v ++ side (a-1)))
  long : ∀ {p a d : ℕ} {v : List ℕ}, p≤1 → Tail (2-p) v → 0 < a+d →
    Fill p (side 0 ++ side 0 ++ side d ++ v ++ side a) →
    0 < a ∧ 0 < d ∧ Fill p (side 0 ++ side 0 ++ side (d-1) ++ v ++ side (a-1))

theorem localCases (D : Deletions) {p a b c : ℕ} {v : List ℕ} (r : p≤1) (tail : Tail (3-p) v)
    (u : 0 < a) (w : 0 < c) (g : Fill p (side a ++ side b ++ side c ++ v)) :
    (p=1 ∧ ∃ i j, i+j=b ∧ Fill 0 (side a ++ side i ++ side j ++ side c ++ v)) ∨
    Fill p (side (a-1) ++ side (b+1) ++ side (c-1) ++ v) := by
  have t : Fill p (side b ++ (side c ++ v ++ side a)) := by
    simp only [List.append_assoc] at g
    simpa only [List.append_assoc] using rotate g
  obtain ⟨M,x,h,o,z⟩ := t
  by_cases y : Clear M x b
  · right
    have f := D.one r tail u w h o z y
    rw [←List.append_assoc] at f
    simpa only [List.append_assoc] using rotate f
  obtain ⟨i,j,q,N,d,k,l,s,m,e⟩ := notClear h o z y
  have : k=0 := by omega
  subst k
  refine .inl ⟨by omega,i,j,q,?_⟩
  have f : Fill 0 _ := ⟨N,d,s,m,e⟩
  rw [←List.append_assoc] at f
  simpa only [List.append_assoc] using rotate f

theorem localLong (D : Deletions) {p a d : ℕ} {v : List ℕ} (r : p≤1) (tail : Tail (2-p) v)
    (u : 0 < a+d) (g : Fill p (side a ++ side 0 ++ side 0 ++ side d ++ v)) :
    0 < a ∧ 0 < d ∧ Fill p (side (a-1) ++ side 0 ++ side 0 ++ side (d-1) ++ v) := by
  simp only [List.append_assoc] at g
  obtain ⟨i,j,w⟩ := D.long (v:=v) r tail u (by simpa only [List.append_assoc] using rotate g)
  exact ⟨i,j,by simpa only [List.append_assoc] using rotate w⟩

theorem realHex (D : Deletions) : HexRules Real6 where
  rot := rot6
  row := by
    intro a b c d e f h i j
    change Fill 0 _ at h ⊢
    have g := localCases D (p:=0) (v:=side d ++ side e ++ side f) (by decide) ⟨[d,e,f],rfl,by simp⟩ i j (b:=b)
      (by simpa only [List.append_assoc] using h)
    simpa only [List.append_assoc] using g.resolve_left (by simp)
  long := by
    intro a d e f h i
    change Fill 0 _ at h
    obtain ⟨_,u,g⟩ := localLong D (p:=0) (v:=side e ++ side f) (a:=a) (d:=d) (by decide) ⟨[e,f],rfl,by simp⟩
      (by omega) (by simpa only [List.append_assoc] using h)
    refine ⟨u,?_⟩;change Fill 0 _;simpa only [List.append_assoc] using g

theorem realPent (D : Deletions) : PentRules Real6 Real5 where
  rot := rot5
  row := by
    intro a b c d e h i j
    change Fill 1 _ at h
    rcases localCases D (p:=1) (v:=side d ++ side e) (by decide) ⟨[d,e],rfl,by simp⟩ i j (b:=b)
      (by simpa only [List.append_assoc] using h) with ⟨_,s,t,l,g⟩|g
    · refine .inl ⟨s,t,l,?_⟩;change Fill 0 _;simpa only [List.append_assoc] using g
    · right;change Fill 1 _;simpa only [List.append_assoc] using g
  long := by
    intro a d e h i
    exact (localLong D (p:=1) (v:=side e) (a:=a) (d:=d) (by decide) ⟨[e],rfl,by simp⟩ (by omega) h).2
  back := by
    intro a b c h i
    obtain ⟨s,_,g⟩ := localLong D (p:=1) (v:=side b) (a:=c) (d:=a)
      (by decide) ⟨[b],rfl,by simp⟩ (by omega) (rot5 (rot5 h))
    exact ⟨s,rot5 (rot5 (rot5 g))⟩

noncomputable def excludeAndSplit (D : Deletions) (n : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) :=
  fromLocal (realHex D) (realPent D) n
end Census

end

/- A197988 2026-12-18. AI-assisted work. All marked sites and the official finiteness conjunct are proved.
   No complete proof of the conjecture or of the geometric mirror quotient is claimed. -/

section
/- Safety -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def Smooth (l : List ℕ) := ∀ i < l.length+1,
  (3::l)[i]?=some 2 ∨ (3::l)[i+1]?=some 2
theorem goodStart (s : Smooth v) : v[0]?=some 2 := by
  simpa using s 0 (by omega)
theorem addTwo (s : Smooth v) : Smooth (2::v) := by
  rintro (_|_|i) h
  · right;rfl
  · left;rfl
  · simpa using s (i+1) (by simp at h;omega)
theorem addPair (s : Smooth v) : Smooth (2::3::v) := by
  rintro (_|_|i) h
  · right;rfl
  · left;rfl
  · simpa using s i (by simp at h;omega)
theorem addPairs (n : ℕ) (s : Smooth v) : Smooth (pairs n ++ v) := by
  induction n with
  | zero => exact s
  | succ n ih => rw [frontSucc,List.append_assoc];exact addPair ih
theorem addSide (n : ℕ) (s : Smooth v) : Smooth (side n ++ v) := addTwo (addPairs n s)
theorem addTail (t : Tail n u) (s : Smooth v) : Smooth (u ++ v) := by
  obtain ⟨w,rfl,rfl⟩ := t
  induction w with
  | nil => exact s
  | cons y w ih => rw [List.flatMap_cons,List.append_assoc];exact addSide y ih
theorem endTwo : Smooth [2] := by
  intro i l
  simp at l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide

theorem pick {f : ℕ → ℕ} {q i : ℕ} (h : readAt f q n=v) (b : i < n) :
    v[i]?=some (f (q+i)) := by rw [←h];simp [readAt,b]
theorem cutRead {f : ℕ → ℕ} {q : ℕ} (h : readAt f q n=u ++ v) (l : u.length=k) :
    readAt f q k=u ∧ readAt f (q+k) (n-k)=v := by
  have g := congrArg List.length h
  simp [readAt,l] at g
  rw [show n=k+(n-k) by omega,splitRead] at h
  have t : (readAt f q k).length=u.length := by simp [readAt,l]
  exact ⟨List.append_inj_left h t,List.append_inj_right h t⟩

theorem safeRest {w : ℕ → ℕ} (s : Smooth v) (h : readAt w 1 v.length=v) :
    HexSafe (v.length+1) w := by
  intro i t
  rcases s i t with j|j
  · cases i with
    | zero => simp at j
    | succ i =>
      change v[i]?=some 2 at j
      rw [pick h (by omega : i < v.length),Nat.add_comm] at j
      exact .inl ⟨by omega,Option.some.inj j⟩
  · change v[i]?=some 2 at j
    have m : i < v.length := by
      by_contra g;rw [List.getElem?_eq_none (by omega)] at j;contradiction
    rw [pick h m,Nat.add_comm] at j
    exact .inr ⟨by omega,Option.some.inj j⟩
end Census

end

section
/- Parser -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def Checks (M : MapData) (d : D M) : ℕ → List ℕ → Prop
| _,[] => True
| i,t::ts => six M (along M d i) ∧ Checks M d (i+t) ts

theorem stripLen (l : ∀ i ∈ u, 0 < i) : (strips u).length=u.sum := by
  induction u with
  | nil => rfl
  | cons t ts ih =>
    have g : 0 < t := l _ (by simp)
    have e := ih (fun i m => l i (by simp [m]))
    change ((List.replicate (t-1) 2 ++ [3]) ++ strips ts).length=_
    simp only [List.length_append,List.length_replicate,List.length_singleton,e,List.sum_cons]
    omega
theorem readChecks (l : ∀ i ∈ u, i=2 ∨ i=3)
    (r : readAt (levels M d) (k+1) u.sum=strips u)
    (h : Checks M d k u) : Runs M (along M d) k u := by
  induction u generalizing k with
  | nil => trivial
  | cons t ts ih =>
    have g := l t (by simp)
    rw [List.sum_cons] at r
    change readAt _ _ _ = (List.replicate (t-1) 2 ++ [3]) ++ strips ts at r
    obtain ⟨e,f⟩ := cutRead (k:=t) r (by simp;omega)
    obtain ⟨a,b⟩ := parsePiece 2 3 (by omega) e
    obtain ⟨x,y⟩ := h
    rw [Nat.add_sub_cancel_left,show k+1+t=k+t+1 by omega] at f
    exact ⟨g,x,a,b,ih (fun i m => l i (by simp [m])) f y⟩

theorem decodeWord (l : 0 < k) (o : d ∈ outside M)
    (u' : boundaryWord M d=[3] ++ (List.replicate (k-1) 2 ++ [3]) ++ v) :
    Slot M d k ∧ readAt (levels M d) (k+1) v.length=v ∧
      (outside M).card=k+1+v.length := by
  have t := congrArg List.length u'
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,
    List.length_replicate,List.length_singleton] at t
  have e : (outside M).card=k+1+v.length := by omega
  rw [fullRead,List.append_assoc] at u'
  obtain ⟨a,b⟩ := cutRead (k:=1) u' rfl
  rw [oneRead,List.singleton_inj] at a
  obtain ⟨r,s⟩ := cutRead (k:=k) b (by simp;omega)
  have z := parsePiece 2 3 (q:=0) l r
  rw [show 0+1+k=k+1 by omega,show (outside M).card-1-k=v.length by omega] at s
  rw [Nat.zero_add] at z
  exact ⟨⟨o,l,a,z.1,z.2⟩,s,e⟩

theorem parseLine (q : Proper p M) (o : d ∈ outside M) (l : legal k u) (s : Smooth v)
    (h : six M d) (g : Checks M d k u)
    (w : boundaryWord M d=[3] ++ (List.replicate (k-1) 2 ++ [3]) ++ (strips u ++ v)) :
    ∃ j L, codes k u=j::L ∧ Fill p ([2] ++ joints L ++
      (List.replicate (5-j) 3 ++ [2]) ++ v) := by
  obtain ⟨slot,t,m⟩ := decodeWord (k:=k) (lt_of_lt_of_le (by decide : 0<3) l.1) o w
  have r := stripLen (u:=u) (by intro i b;have:=l.2.2 i b;omega)
  obtain ⟨z,f⟩ := cutRead t r
  rw [List.length_append,r] at m
  rw [List.length_append,r,Nat.add_sub_cancel_left,show k+1+u.sum=k+u.sum+1 by omega] at f
  have ln : Line M d k u := by
    refine ⟨l.1,l.2.1,by omega,slot,h,?_⟩
    exact runsShift (r:=k) (fun i => chain d k i) (by rw [Nat.add_zero];exact readChecks l.2.2 z g)
  let W (i : ℕ) := levels M d (k+u.sum+i)
  have j : readAt W 1 v.length=v := by
    refine Eq.trans (equalRead ?_) f
    intro i _;simp [W,Nat.add_assoc]
  have lg : HexLarge p k u (v.length+1) W ⟨M,d⟩ :=
    ⟨q,ln,by change (outside M).card=_;omega,fun _ _ _ => rfl⟩
  obtain ⟨y,t',_⟩ := AddHex.down l (safeRest s j) lg
  rw [AddHex.hexShapeTarget l (by omega)] at t'
  obtain ⟨hn,x,i,L,e,a,_,b⟩ := t'
  rw [Nat.add_sub_cancel,j] at b
  exact ⟨i,L,e,_,x,hn,a,b⟩
end Census

end

section
/- EdgeStart -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem rollBack (o : x ∈ outside M) (h : boundaryWord M x=v ++ [3]) :
    ∃ d ∈ outside M, face M d=x ∧ boundaryWord M d=3::v := by
  have l := congrArg List.length h
  rw [boundaryWord,List.length_map,List.length_range,List.length_append,List.length_singleton] at l
  let d := along M x v.length
  have t : along M d 1=x := by rw [show d=along M x v.length from rfl,chain,←l,lap o]
  have t' : face M d=x := by simpa [along] using t
  rw [fullRead] at h
  obtain ⟨u,r⟩ := cutRead h rfl
  rw [l,Nat.add_sub_cancel_left,Nat.zero_add,oneRead,List.singleton_inj] at r
  refine ⟨d,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),t',?_⟩
  rw [fullRead,l,Nat.add_comm,splitRead,Nat.zero_add,oneRead,
    show levels M d 0=3 from r,List.singleton_append]
  congr 1
  refine Eq.trans (equalRead ?_) u
  intro i _
  simp only [levels,Nat.zero_add,←chain d 1 i,t]

theorem firstSix (h : Local M) (m : face M d=x) (l : degree M x=2)
    (c : six M x) : six M d := by
  subst x
  have g : face M (M.flip (face M d))=M.flip d := by
    change M.turn (M.flip (M.flip (face M d)))=_
    rw [h.inv]
    exact (h.ofTwo l (tailFlip d).symm (h.move _)).1
  unfold six at *
  have y := sameOrb (step (face M) (M.flip (face M d)))
  rw [g] at y
  rw [←y];exact c

theorem stepChecks (m : face M d=x) (s : Clear M x (b+1)) :
    Checks M d 3 (leg (b+1)) := by
  have h (i : ℕ) (l : i ≤ b) : six M (along M d (3+2*i)) := by
    have q : along M d 1=x := by simpa [along] using m
    rw [show 3+2*i=1+2*(i+1) by omega,←chain,q]
    exact s _ (by omega)
  have r (n i : ℕ) (e : n+i=b) :
      Checks M d (3+2*i) (List.replicate n 2 ++ [3]) := by
    induction n generalizing i with
    | zero => exact ⟨h i (by omega),trivial⟩
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append]
      refine ⟨h i (by omega),?_⟩
      rw [show 3+2*i+2=3+2*(i+1) by omega]
      exact ih (i+1) (by omega)
  exact r b 0 rfl
theorem degStart (o : x ∈ outside M) (h : boundaryWord M x=side b ++ v) :
    degree M x=2 := by
  have t := atWord x 0 (card_pos.mpr ⟨_,o⟩)
  rw [h] at t
  exact Option.some.inj t.symm
end Census

end

section
/- OneDel -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def tailWord (a c : ℕ) (v : List ℕ) := pairs c ++ v ++ side a ++ [2]
theorem smoothTail (r : Tail n v) : Smooth (tailWord a c v) := by
  simp only [tailWord,List.append_assoc]
  exact addPairs _ (addTail r (addSide _ endTwo))
theorem endLabel (a : ℕ) : side (a+1)=side a ++ [2,3] := by simp [side,List.replicate_succ']
theorem prefixWord (b c a : ℕ) (v : List ℕ) :
    side b ++ (side (c+1) ++ v ++ side (a+1))=
    (side b ++ [2,2,3] ++ tailWord a c v) ++ [3] := by
  rw [endLabel a,←AddHex.triple (Nat.succ_pos c)]
  simp [tailWord,List.append_assoc]
theorem finishDel (t : Fill p ([2] ++ revPairs b ++ [3,2] ++ tailWord a c v)) :
    Fill p (side (b+1) ++ (side c ++ v ++ side a)) := by
  rw [AddHex.switch,tailWord] at t
  have g : Fill p ((pairs (b+1) ++ side c ++ v ++ side a) ++ [2]) := by
    rw [pairSucc]
    simpa [List.append_assoc,show side c=2::pairs c from rfl] using t
  have y := rotate g
  change Fill p ((2::pairs (b+1)) ++ _)
  simpa [List.append_assoc] using y

theorem deleteSide (r : Tail n v) (q : Proper p M) (o : x ∈ outside M)
    (w : boundaryWord M x=side b ++ (side (c+1) ++ v ++ side (a+1)))
    (z : Clear M x b) : Fill p (side (b+1) ++ (side c ++ v ++ side a)) := by
  have g := degStart o w
  rw [prefixWord] at w
  obtain ⟨d,y,m,t⟩ := rollBack o w
  have s := firstSix q.basic m g (z 0 (by omega))
  have u : Smooth (tailWord a c v) := smoothTail r
  apply finishDel
  cases b with
  | zero =>
    obtain ⟨j,L,e,f⟩ := parseLine q y (k:=4) (u:=[]) ⟨by decide,by decide,by simp⟩ u s trivial
      (by rw [t];rfl)
    change [4]=j::L at e
    cases e;exact f
  | succ b =>
    have l : legal 3 (leg (b+1)) := ⟨by decide,by decide,fun _ h => legMem h⟩
    obtain ⟨j,L,e,f⟩ := parseLine q y l u s (stepChecks m z) (by
      rw [t,←AddHex.triple (Nat.succ_pos b),legStrips];simp [List.append_assoc])
    rw [codeOne (by omega)] at e
    cases e
    rw [joint3] at f;exact f
end Census

end

section
/- SlotLimit -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem slotLimit (q : Proper p M) (s : Slot M d k) :
    k < (orbit (face M) (M.flip d)).card ∧ (orbit (face M) (M.flip d)).card ≤ 6 := by
  have t := q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic s.outer))
  refine ⟨?_,by omega⟩
  rw [←s.count]
  apply card_lt_card
  exact ⟨s.sub q.basic,fun h => s.noNext q.basic (h (orb.mpr (step _ _)))⟩

theorem nextCubic (q : Proper p M) (o : d ∈ outside M) (g : degree M d=3) :
    ∃ k, Slot M d k := by
  have e : ∃ i : ℕ, 0 < i ∧ levels M d i=3 := by
    refine ⟨_,card_pos.mpr ⟨_,o⟩,?_⟩
    rw [levels,lap o,g]
  let k := Nat.find e
  obtain ⟨pos,h⟩ := Nat.find_spec e
  refine ⟨k,o,pos,g,h,?_⟩
  intro i l m
  exact (q.basic.deg _).resolve_left (fun v => Nat.find_min e m ⟨l,v⟩)

theorem impossible (q : Proper p M) (o : d ∈ outside M)
    (e : boundaryWord M d=3::2::2::2::2::2::v) : False := by
  have l := congrArg List.length e
  simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at l
  have r := atWord d 0 (by omega)
  rw [e] at r
  obtain ⟨k,s⟩ := nextCubic q o (Option.some.inj r.symm)
  obtain ⟨a,b⟩ := slotLimit q s
  have m := s.pos
  have g := atWord d k (by omega)
  rw [s.right,e] at g
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with h|h|h|h|h <;>
    subst k <;> simp at g

theorem fiveTwosAux {z : List ℕ} (g : Fill p ([2,2,2,2,2] ++ z ++ v)) (m : 3 ∈ v) : False := by
  induction v using List.reverseRecOn generalizing z with
  | nil => simp at m
  | append_singleton v a ih =>
    have h := rotate (u:=[2,2,2,2,2] ++ z ++ v) (v:=[a]) (p:=p)
      (by rw [List.append_assoc];exact g)
    obtain ⟨M,d,q,o,t⟩ := h
    have r := atWord d 0 (card_pos.mpr ⟨_,o⟩)
    rw [t] at r
    have y : a=degree M d := Option.some.inj r
    rcases q.basic.deg d with l|l
    · rw [y,l] at t;exact impossible q o t
    · have : a=2 := y.trans l
      rw [this] at t m
      exact ih (z:=2::z) ⟨M,d,q,o,t⟩ (by simpa using m)

theorem fiveTwos (g : Fill p (2::2::2::2::2::v)) (m : 3 ∈ v) : False :=
  fiveTwosAux (z:=[]) (v:=v) g m

end Census

end

section
/- LongEnds -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem twoHead (h : Tail n v) (l : 0 < n) (a : ℕ) :
    ∃ w, v ++ side a = 2::2::w := by
  obtain ⟨w,rfl,rfl⟩ := h
  cases w with
  | nil => simp at l
  | cons x w =>
    cases x with
    | zero => cases w <;> simp [side]
    | succ x => simp [side,List.replicate_succ]

theorem endsPos {z : ℕ} (l : p≤1) (r : Tail (2-p) v) (t : 0 < a+z)
    (h : Fill p (side 0 ++ side 0 ++ side z ++ v ++ side a)) : 0 < a ∧ 0 < z := by
  by_cases A : a=0
  · subst a
    cases z with
    | zero => omega
    | succ z =>
      have j := rotate h
      rw [←AddHex.triple (Nat.succ_pos z)] at j
      exact (fiveTwos (v:=3::(pairs (z.succ-1) ++ v)) j (by simp)).elim
  by_cases Z : z=0
  · subst z
    obtain ⟨w,e⟩ := twoHead r (by omega) a
    have m : 3 ∈ v ++ side a := by
      apply List.mem_append.mpr;right
      cases a with
      | zero => contradiction
      | succ a => rw [endLabel];simp
    rw [e] at m
    simp at m
    rw [List.append_assoc _ v,e] at h
    exact (fiveTwos (v:=w) h m).elim
  omega

theorem guardSmooth (o : d ∈ outside M) (w : boundaryWord M d=3::v)
    (s : Smooth v) : Guard M d := by
  intro y m a b
  obtain ⟨i,l,rfl⟩ := enumerate o m
  have e := congrArg List.length w
  rw [boundaryWord,List.length_map,List.length_range,List.length_cons] at e
  have f := atWord d i l
  rw [w] at f
  rcases s i (by omega) with z|z
  · rw [f] at z;exact (by unfold along at a;rw [Option.some.inj z] at a;contradiction)
  · have r : i+1<(outside M).card := by
      by_contra h;rw [List.getElem?_eq_none (by rw [List.length_cons];omega)] at z;contradiction
    have j := atWord d (i+1) r
    rw [w,pow_succ',mul_apply] at j
    rw [j] at z
    change degree M (face M (((face M)^i) d))=3 at b
    rw [Option.some.inj z] at b;contradiction
end Census

end

section
/- DeletionsDone -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem cutFive (q : Proper p M) (o : d ∈ outside M)
    (e : boundaryWord M d=3::2::2::2::2::3::v) (s : Smooth v) :
    Fill p (2::2::v) := by
  obtain ⟨w,r,l⟩ := decodeWord (k:=5) (v:=v) (by decide) o e
  obtain ⟨a,b⟩ := slotLimit q w
  have g := guardSmooth o e (addTwo (addTwo (addTwo (addPair s))))
  obtain ⟨X⟩ := w.cut q (by decide) g (by omega)
  refine ⟨_,X.frame.mark,X.proper,X.marked,?_⟩
  have h : ((boundaryWord M X.frame.y).take ((outside M).card-5)).drop 1=v := by
    have j : readAt (levels M X.frame.y) 1 v.length=v := by
      refine Eq.trans (equalRead ?_) r
      intro i _
      have f : X.frame.y=along M d 5 := w.end_eq X
      rw [levels,levels,f,chain,Nat.add_assoc]
    have m : (outside M).card=1+v.length+5 := by omega
    rw [fullRead,m,splitRead _ 0 (1+v.length) 5,Nat.add_sub_cancel,
      List.take_append_of_le_length (by simp [readAt]),
      List.take_of_length_le (by simp [readAt]),splitRead _ 0 1 v.length,Nat.zero_add,j,oneRead]
    rfl
  rw [X.word,replacement,h];rfl

theorem deleteLong (r : Tail n v)
    (f : Fill p (side 0 ++ side 0 ++ side (c+1) ++ v ++ side (a+1))) :
    Fill p (side 0 ++ side 0 ++ side c ++ v ++ side a) := by
  obtain ⟨M,x,h,o,e⟩ := f
  have z : boundaryWord M x=(2::2::2::2::3::tailWord a c v) ++ [3] := by
    rw [e,endLabel a,←AddHex.triple (Nat.succ_pos c)]
    simp [tailWord,side,List.append_assoc]
  obtain ⟨d,m,_,w⟩ := rollBack o z
  have j := cutFive h m w (smoothTail r)
  have b : Fill p (([2,2] ++ pairs c ++ v ++ side a) ++ [2]) := by
    simpa [tailWord,List.append_assoc] using j
  simpa [side,pairs,List.append_assoc] using rotate b

theorem provedDeletions : Deletions where
  one := by
    intro p a b c v M x _ r A C h o u l
    cases a with
    | zero => omega
    | succ a =>
      cases c with
      | zero => omega
      | succ c => exact deleteSide r h o u l
  long := by
    intro p a d v l r h g
    obtain ⟨A,D⟩ := endsPos l r h g
    refine ⟨A,D,?_⟩
    cases a with
    | zero => omega
    | succ a =>
      cases d with
      | zero => omega
      | succ d => exact deleteLong r g

theorem flatReal : HexRules Real6 := realHex provedDeletions
theorem pentReal : PentRules Real6 Real5 := realPent provedDeletions
theorem pentIneq {a b c d e : ℕ} (g : Real5 a b c d e) : a ≤ c+d :=
  inequality flatReal pentReal g
theorem noException {j k : ℕ} (n : 0 < j+k) : ¬Real5 j 0 k (j+k) (j+k) :=
  markedHex flatReal pentReal rfl n
noncomputable def indexedEquiv {j k : ℕ} (n : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) :=
  excludeAndSplit provedDeletions n
end Census

end

section
/- ClassesRow -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {P Q : Mark → Prop} {N : MapData} {y : D N}
theorem alongIso (i : ℕ) : SameMarked M N (along M x i) (along N y i) ↔ SameMarked M N x y := by
  refine ⟨pullMark i,?_⟩
  rintro ⟨e,f,r,m⟩
  refine ⟨e,f,r,?_⟩
  induction i with
  | zero => exact m
  | succ i ih =>
    change e (((face M)^(i+1)) x)=((face N)^(i+1)) y
    rw [pow_succ',pow_succ',mul_apply,mul_apply]
    exact (r _).trans ((congrArg N.turn (f _)).trans (congrArg (face N) ih))

noncomputable def correspond (R : Mark → Mark → Prop)
    (F : ∀ x, P x → ∃ y, Q y ∧ R x y)
    (G : ∀ y, Q y → ∃ x, P x ∧ R x y)
    (I : ∀ {x y z w}, R x y → R z w →
      (SameMarked x.map z.map x.dart z.dart ↔ SameMarked y.map w.map y.dart w.dart)) :
    MarkedClasses P ≃ MarkedClasses Q := by
  have f (x : Subtype P) : ∃ y : Subtype Q, R x.val y.val := by
    obtain ⟨y,t,u⟩ := F _ x.property
    exact ⟨⟨y,t⟩,u⟩
  have g (y : Subtype Q) : ∃ x : Subtype P, R x.val y.val := by
    obtain ⟨x,t,u⟩ := G _ y.property
    exact ⟨⟨x,t⟩,u⟩
  let A (x : Subtype P) := (f x).choose
  let B (y : Subtype Q) := (g y).choose
  have h (x : Subtype P) : R x.val (A x).val := (f x).choose_spec
  have j (y : Subtype Q) : R (B y).val y.val := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk (rel Q) (A x)) (fun x y e =>
    Quot.sound ((I (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk (rel P) (B y)) (fun x y e =>
    Quot.sound ((I (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=rel P) (a:=B (A u)) (b:=u)
      ((I (j (A u)) (h u)).mpr (sameSelf (A u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=rel Q) (a:=A (B u)) (b:=u)
      ((I (h (B u)) (j u)).mp (sameSelf (B u).val))

def Plain (p : ℕ) (w : List ℕ) (z : Mark) :=
  Proper p z.map ∧ z.dart ∈ outside z.map ∧ boundaryWord z.map z.dart=w
def shift (k : ℕ) (x : Mark) : Mark := ⟨x.map,along x.map x.dart k⟩
noncomputable def moveMark (k : ℕ) (f : ∀ x, P x → Q (shift k x))
    (g : ∀ y, Q y → ∃ x, P x ∧ shift k x=y) :
    MarkedClasses P ≃ MarkedClasses Q :=
  correspond (fun x y => shift k x=y) (fun x h => ⟨_,f x h,rfl⟩) g (by
    rintro x y z w rfl rfl;exact (alongIso k).symm)

theorem rollWord (o : x ∈ outside M) (t : boundaryWord M x=u ++ v) :
    boundaryWord M (along M x u.length)=v ++ u := by
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,List.length_append] at l
  rw [fullRead,l,splitRead,Nat.zero_add] at t
  have b : (readAt (levels M x) 0 u.length).length=u.length := by simp [readAt]
  rw [fullRead,l,Nat.add_comm,splitRead,Nat.zero_add]
  apply congrArg₂ List.append
  · refine Eq.trans (equalRead ?_) (List.append_inj_right t b);intro r _;simp [levels,chain]
  · refine Eq.trans (equalRead ?_) (List.append_inj_left t b);intro r _
    simp only [levels,Nat.zero_add,chain,←Nat.add_assoc,←l]
    rw [←chain x (outside M).card r,lap o]

noncomputable def rotateClasses (p : ℕ) (u v : List ℕ) :
    MarkedClasses (Plain p (u++v)) ≃ MarkedClasses (Plain p (v++u)) := by
  apply moveMark u.length
  · rintro ⟨M,x⟩ ⟨h,o,t⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),rollWord o t⟩
  · rintro ⟨M,x⟩ ⟨h,o,t⟩
    change boundaryWord M x=v++u at t
    have l := congrArg List.length t
    rw [boundaryWord,List.length_map,List.length_range,List.length_append] at l
    refine ⟨⟨M,along M x v.length⟩,⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),rollWord o t⟩,?_⟩
    change Mark.mk M (along M (along M x v.length) u.length)=_
    rw [chain,←l,lap o]
end Census

end

section
/- Chain -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem largeOf (q : Proper p M) (o : d ∈ outside M) (l : legal k u) {f : ℕ → ℕ} (s : readAt f 1 v.length=v)
    (h : six M d) (g : Checks M d k u)
    (w : boundaryWord M d=[3] ++ (List.replicate (k-1) 2 ++ [3]) ++ (strips u ++ v)) :
    HexLarge p k u (v.length+1) f ⟨M,d⟩ := by
  obtain ⟨slot,t,m⟩ := decodeWord (k:=k) (lt_of_lt_of_le (by decide : 0<3) l.1) o w
  have r := stripLen (u:=u) (by intro i b;have:=l.2.2 i b;omega)
  obtain ⟨z,f⟩ := cutRead t r
  rw [List.length_append,r] at m
  rw [List.length_append,r,Nat.add_sub_cancel_left,show k+1+u.sum=k+u.sum+1 by omega] at f
  have ln : Line M d k u := by
    refine ⟨l.1,l.2.1,by omega,slot,h,?_⟩
    exact runsShift (r:=k) (fun i => chain d k i) (by rw [Nat.add_zero];exact readChecks l.2.2 z g)
  let W (i : ℕ) := levels M d (k+u.sum+i)
  have j : readAt W 1 v.length=v := by
    refine Eq.trans (equalRead ?_) f
    intro i _;simp [W,Nat.add_assoc]
  refine ⟨q,ln,by change (outside M).card=_;omega,?_⟩
  intro i a b
  cases i with
  | zero => omega
  | succ i =>
    have g := pick j (by omega : i < v.length)
    rw [pick s (by omega : i < v.length)] at g
    rw [Nat.add_comm 1] at g
    exact (Option.some.inj g).symm

def sourceWord (k : ℕ) (u v : List ℕ) :=
  [3] ++ (List.replicate (k-1) 2 ++ [3]) ++ (strips u ++ v)
def newWord (j : ℕ) (L v : List ℕ) :=
  [2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2]) ++ v
def Clean (p k : ℕ) (u v : List ℕ) (z : Mark) :=
  Plain p (sourceWord k u v) z ∧ ∀ i < k+u.sum, six z.map (along z.map z.dart i)
theorem checksFrom (pos : ∀ t ∈ u, 0 < t) (g : ∀ i, k ≤ i → i < k+u.sum → six M (along M d i)) :
    Checks M d k u := by
  induction u generalizing k with
  | nil => trivial
  | cons a u ih =>
    rw [List.sum_cons] at g
    have t := pos a (by simp)
    exact ⟨g k le_rfl (by omega),ih (fun z h => pos z (by simp [h])) (by intro i r t;exact g _ (by omega) (by omega))⟩

theorem cleanEq {f : ℕ → ℕ} (l : legal k u) (s : Smooth v) (w : readAt f 1 v.length=v) :
    Clean p k u v=HexLarge p k u (v.length+1) f := by
  funext z;apply propext
  constructor
  · rintro ⟨⟨h,o,t⟩,g⟩
    have i := l.1
    exact largeOf h o l w (g 0 (by omega)) (checksFrom (fun t h => by have := l.2.2 t h;omega) (by intro j _ a;exact g _ a)) t
  intro a
  obtain ⟨y,_,r⟩ := AddHex.down l (safeRest s w) a
  obtain ⟨h,o,t,g⟩ := a
  have b := outsideWord o t g
  rw [Nat.add_sub_cancel,w] at b
  exact ⟨⟨h,o.slot.outer,by simpa [sourceWord,strips,List.append_assoc] using b⟩,
    fun i a => selected r o i a⟩

noncomputable def chainEquiv {j : ℕ} {L : List ℕ} (p : ℕ) (l : legal k u)
    (s : Smooth v) (e : codes k u=j::L) :
    MarkedClasses (Clean p k u v) ≃ MarkedClasses (Plain p (newWord j L v)) := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have w : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  rw [cleanEq l s w]
  refine (rowEquiv p l (safeRest s w)).trans ?_
  rw [AddHex.hexShapeTarget l (by omega)]
  symm
  apply moveMark (Width L)
  · rintro ⟨M,x⟩ ⟨h,o,g⟩
    exact ⟨h,x,j,L,e,o,rfl,by rw [Nat.add_sub_cancel,w];exact g⟩
  · rintro ⟨M,x⟩ ⟨h,y,i,t,r,o,b,g⟩
    rw [e] at r;cases r
    rw [Nat.add_sub_cancel,w] at g
    exact ⟨⟨M,y⟩,⟨h,o,g⟩,congrArg (Mark.mk M) b⟩
end Census

end

section
/- OneIso -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def firstSlot (b : ℕ) := if b=0 then 4 else 3
def others (b : ℕ) := if b=0 then [] else leg b
def ClearWord (p b : ℕ) (v : List ℕ) (z : Mark) :=
  Plain p (side b ++ v) z ∧ Clear z.map z.dart b
theorem legOK (b : ℕ) : legal (firstSlot b) (others b) := by
  cases b with
  | zero => exact ⟨by decide,by decide,by simp [others]⟩
  | succ b => exact ⟨by simp [firstSlot],by simp [firstSlot],fun _ h => legMem h⟩
theorem sideCode (b : ℕ) : codes (firstSlot b) (others b)=4::run3 b := by
  cases b with
  | zero => rfl
  | succ b => exact codeOne (Nat.succ_pos b)
theorem sideSource (b : ℕ) (v : List ℕ) :
    sourceWord (firstSlot b) (others b) v=[3] ++ (side b ++ [2,2,3] ++ v) := by
  cases b with
  | zero => rfl
  | succ b =>
    change sourceWord 3 (leg (b+1)) v=_
    rw [sourceWord,←AddHex.triple (Nat.succ_pos b),legStrips]
    simp [List.append_assoc]
theorem packClean (q : Proper p M) (o : d ∈ outside M) (l : legal k u) (s : Smooth v)
    (h : six M d) (g : Checks M d k u) (t : boundaryWord M d=sourceWord k u v) :
    Clean p k u v ⟨M,d⟩ := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have w : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  rw [cleanEq l s w]
  exact largeOf q o l w h g t

noncomputable def oneInput (p a b c : ℕ) (r : Tail n v) :
    MarkedClasses (Clean p (firstSlot b) (others b) (tailWord a c v)) ≃
    MarkedClasses (ClearWord p b (side (c+1) ++ v ++ side (a+1))) := by
  apply moveMark 1
  · rintro ⟨M,d⟩ ⟨⟨q,o,w⟩,h⟩
    refine ⟨⟨q,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),?_⟩,?_⟩
    · rw [prefixWord]
      exact rollWord (u:=[3]) o (w.trans (sideSource b _))
    intro i hi
    change six M (along M (along M d 1) (2*i))
    rw [chain]
    apply h
    cases b <;> simp [firstSlot,others,leg,List.sum_replicate] <;> omega
  · rintro ⟨M,x⟩ ⟨⟨q,o,w⟩,h⟩
    change boundaryWord M x=side b ++ _ at w
    have j := degStart o w
    rw [prefixWord] at w
    obtain ⟨d,y,m,t⟩ := rollBack o w
    refine ⟨⟨M,d⟩,packClean q y (legOK b) (smoothTail r) (firstSix q.basic m j (h 0 (by omega))) ?_ ?_,?_⟩
    · cases b with
      | zero => trivial
      | succ b => exact stepChecks m h
    · rw [sideSource];exact t
    · exact congrArg (Mark.mk M) (show along M d 1=x by simpa [along] using m)
noncomputable def oneSideEquiv (p a b c : ℕ) (r : Tail n v) :
    MarkedClasses (ClearWord p b (side (c+1) ++ v ++ side (a+1))) ≃
    MarkedClasses (Plain p (side (b+1) ++ (side c ++ v ++ side a))) := by
  refine (oneInput p a b c r).symm.trans ((chainEquiv p (legOK b) (smoothTail r) (sideCode b)).trans ?_)
  have e : newWord 4 (run3 b) (tailWord a c v)=(pairs (b+1) ++ side c ++ v ++ side a) ++ [2] := by
    rw [newWord,joint3,AddHex.switch,tailWord,pairSucc]
    simp [List.append_assoc,show side c=2::pairs c from rfl]
  rw [e]
  simpa [side,pairs,List.append_assoc] using rotateClasses p (pairs (b+1) ++ side c ++ v ++ side a) [2]
noncomputable def unshiftQuad (j k : ℕ) :
    MarkedClasses (Plain 2 (quad j k)) ≃ MarkedClasses (QuadAt j k) := by
  apply moveMark (2*j)
  · rintro ⟨M,x⟩ ⟨h,o,w⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),x,o,rfl,w⟩
  · rintro ⟨M,x⟩ ⟨h,_,y,o,t,w⟩
    exact ⟨⟨M,y⟩,⟨h,o,w⟩,congrArg (Mark.mk M) t⟩
noncomputable def plainSite {j k : ℕ} (h : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (Plain 2 (quad j k)) :=
  (indexedEquiv h).trans (unshiftQuad j k).symm
end Census

end

section
/- Empty -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem squareEmpty (g : Fill p [2,2,2,2]) : False := by
  obtain ⟨M,x,h,o,w⟩ := g
  have l := congrArg List.length w
  simp [boundaryWord] at l
  have t (y : D M) (b : y ∈ outside M) : degree M y=2 := by
    obtain ⟨i,r,rfl⟩ := enumerate o b
    have e := atWord x i r
    rw [w] at e
    have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases z with j|j|j|j <;> subst i <;> exact Option.some.inj e.symm
  have f : orbit (face M) (M.flip x) ⊆ (outside M).image M.flip := by
    intro z hz
    obtain ⟨i,rfl⟩ := (orb.mp hz).exists_nat_pow_eq
    clear hz
    induction i with
    | zero => exact mem_image.mpr ⟨x,o,by simp⟩
    | succ i ih =>
      obtain ⟨y,a,e⟩ := mem_image.mp ih
      let d := (face M)⁻¹ y
      have m : face M d=y := Equiv.apply_symm_apply _ _
      have r : d ∈ outside M := orb.mpr (sameCycle_apply_right.mp (by rw [m];exact orb.mp a))
      refine mem_image.mpr ⟨d,r,?_⟩
      rw [pow_succ',mul_apply,←e,←m]
      symm
      change M.turn (M.flip (M.flip (face M d)))=_
      rw [h.basic.inv]
      exact (h.basic.ofTwo (by rw [m];exact t y a) (tailFlip d).symm (h.basic.move _)).1
  have z := (card_le_card f).trans card_image_le
  have v := h.sizes _ ((interior _ _).mpr (Disk.Output.otherFace h.basic o))
  omega

def W (a b c d : ℕ) := side a ++ (side b ++ side c ++ side d)
abbrev Q4 (a b c d : ℕ) := MarkedClasses (Plain 2 (W a b c d))
theorem zerosAux (m s : ℕ) (g : Fill 2 (W 0 0 m s)) : False := by
  induction m generalizing s with
  | zero =>
    cases s with
    | zero => exact squareEmpty g
    | succ s =>
      unfold W at g
      rw [←AddHex.triple (Nat.succ_pos s)] at g
      exact fiveTwos (v:=3::pairs s) g (by simp)
  | succ m ih =>
    cases s with
    | zero =>
      have t := rotate (u:=side 0 ++ side 0 ++ side (m+1)) (v:=side 0)
        (p:=2) (by simpa [W,List.append_assoc] using g)
      rw [←AddHex.triple (Nat.succ_pos m)] at t
      exact fiveTwos (v:=3::pairs m) t (by simp)
    | succ s =>
      have r := deleteLong (p:=2) (a:=s) (c:=m) (v:=[]) (n:=0)
        ⟨[],rfl,rfl⟩ (by simpa [W,List.append_assoc] using g)
      exact ih s (by simpa [W,List.append_assoc] using r)
theorem zeros4 (m s : ℕ) : IsEmpty (Q4 0 0 m s) := by
  constructor;intro z
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,h⟩
  exact zerosAux m s ⟨M,x,h⟩
end Census

end

section
/- ActualRows -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {d' s t : ℕ}
noncomputable def spin (a b c d : ℕ) : Q4 a b c d ≃ Q4 b c d a := by
  simpa [Q4,W,List.append_assoc] using rotateClasses 2 (side a) (side b ++ side c ++ side d)
theorem clearAll {z : Mark} (f : bare Real5 a b c d') (h : Plain 2 (W a b c d') z) :
    Clear z.map z.dart a := by
  obtain ⟨q,o,w⟩ := h
  by_contra bad
  obtain ⟨i,j,l,N,y,r,m,g,u,e⟩ := notClear (v:=side b ++ side c ++ side d') q o w bad
  have h : r=1 := by omega
  subst r
  exact f i j l ⟨N,y,g,u,by simpa [List.append_assoc] using e⟩
noncomputable def peelA (B : 0 < b) (D : 0 < d') (f : bare Real5 a b c d') :
    Q4 a b c d' ≃ Q4 (a+1) (b-1) c (d'-1) := by
  have e : Plain 2 (W a b c d')=ClearWord 2 a (side b ++ side c ++ side d') := by
    funext z;apply propext;exact ⟨fun h => ⟨h,clearAll f h⟩,fun h => h.1⟩
  unfold Q4
  rw [e]
  simpa [W,Nat.sub_add_cancel B,Nat.sub_add_cancel D] using
    oneSideEquiv 2 (d'-1) a (b-1) (n:=1) (v:=side c) ⟨[c],rfl,by simp⟩
noncomputable def peelB (A : 0 < a) (C : 0 < c) (f : bare Real5 b c d' a) :
    Q4 a b c d' ≃ Q4 (a-1) (b+1) (c-1) d' :=
  (spin _ _ _ _).trans ((peelA C A f).trans (spin _ _ _ _).symm)
noncomputable def peelC (B : 0 < b) (D : 0 < d') (f : bare Real5 c d' a b) :
    Q4 a b c d' ≃ Q4 a (b-1) (c+1) (d'-1) :=
  (spin _ _ _ _).trans ((peelB B D f).trans (spin _ _ _ _).symm)
noncomputable def paired (A : 0 < a) (H : a+b < s) :
    Q4 a b s s ≃ Q4 a b (s-1) (s-1) := by
  by_cases m : b=0
  · subst b
    have e : Q4 a 0 s s ≃ Q4 (a-1) 1 (s-1) s :=
      peelB A (by omega) (forced flatReal pentReal (by omega))
    have r := peelA (a:=a-1) (b:=1) (c:=s-1) (d':=s) (by omega) (by omega)
      (forced flatReal pentReal (by omega))
    rw [Nat.sub_add_cancel A] at r
    exact e.trans r
  have e : Q4 a b s s ≃ Q4 (a+1) (b-1) s (s-1) :=
    peelA (by omega) (by omega) (forced flatReal pentReal (by omega))
  have r := peelB (a:=a+1) (b:=b-1) (c:=s) (d':=s-1) (by omega) (by omega)
    (forced flatReal pentReal (by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at r
  exact e.trans r

noncomputable def threeSteps (A : 0 < a) (H : a+1 < s) :
    Q4 a 1 a s ≃ Q4 a 0 a (s-2) := by
  have e : Q4 a 1 a s ≃ Q4 (a-1) 2 (a-1) s :=
    peelB A A (forced flatReal pentReal (by omega))
  have r : Q4 (a-1) 2 (a-1) s ≃ Q4 a 1 (a-1) (s-1) := by
    simpa only [Nat.sub_add_cancel A] using
      peelA (a:=a-1) (b:=2) (c:=a-1) (d':=s) (by omega) (by omega) (forced flatReal pentReal (by omega))
  have w := peelC (a:=a) (b:=1) (c:=a-1) (d':=s-1) (by omega) (by omega)
    (forced flatReal pentReal (by omega))
  rw [Nat.sub_add_cancel A] at w
  exact (e.trans r).trans w

def oriented4 : Quad := fun a b c d _ => Q4 a b c d
noncomputable def actualRows : Rows oriented4 where
  zeros m s _ := zeros4 m s
  tiny s _ h := by
    constructor;intro x
    have e : Q4 1 0 1 s ≃ Q4 0 1 0 s :=
      peelB (by omega) (by omega) (forced flatReal pentReal (by omega))
    have r : Q4 0 1 0 s ≃ Q4 1 0 0 (s-1) :=
      peelA (by omega) (by omega) (forced flatReal pentReal (by omega))
    exact (zeros4 (s-1) 1).false (spin _ _ _ _ (r (e x)))
  parallel _ _ _ _ A _ H _ := paired A H
  center t s _ h g := peelB (a:=t) (b:=0) (c:=t) (d':=s) (by omega) (by omega)
    (forced flatReal pentReal (by omega))
  arms t s _ h g := threeSteps (a:=t-1) (s:=s) (by omega) (by omega)

theorem onlyStop {j k : ℕ} (D : StopLaw oriented4) (n : 0 < j+k) (h : k ≤ j) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=(j+k+1)^2/4-((j-k)^2+3)/12 := by
  have t := orientedCount actualRows D (j+k) k (by omega)
  unfold full at t;rw [Nat.add_sub_cancel] at t
  have e : MarkedClasses (TriAt j k) ≃ Q4 j k (j+k) (j+k) := by
    simpa [quad,Q4,W,List.append_assoc] using plainSite n
  have z := imbalance (n:=j+k) (a:=k) (by omega)
  rw [show j+k-2*k=j-k by omega] at z
  have : Finite (Q4 j k (j+k) (j+k)) := t.1
  exact ⟨Finite.of_equiv _ e.symm,(Nat.card_congr e).trans (t.2.trans z)⟩
end Census

end

section
/- Partition -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {P : Mark → Prop} {y z : Mark}
theorem sameSymm (g : SameMarked y.map z.map y.dart z.dart) :
    SameMarked z.map y.map z.dart y.dart := by
  obtain ⟨e,h,l,t⟩ := g
  exact ⟨e.symm,fun u => e.symm_apply_eq.mpr (by rw [h,Equiv.apply_symm_apply]),
    fun u => e.symm_apply_eq.mpr (by rw [l,Equiv.apply_symm_apply]),e.symm_apply_eq.mpr t.symm⟩
theorem classesEq (x y : Subtype P) :
    Quot.mk (rel P) x=Quot.mk (rel P) y ↔ rel P x y := by
  refine ⟨?_,Quot.sound⟩
  have trans {x y z : Subtype P} (a : rel P x y) (b : rel P y z) : rel P x z := by
    obtain ⟨f,m,n,l⟩ := a
    obtain ⟨g,o,p,u⟩ := b
    exact ⟨f.trans g,fun t => by simp [m,o],fun t => by simp [n,p],by simp [l,u]⟩
  let D : MarkedClasses P → Prop := Quot.lift (rel P x) (fun a b h => propext
    ⟨fun t => trans t h,fun t => trans t (sameSymm (y:=a.val) (z:=b.val) h)⟩)
  intro e
  change D (Quot.mk (rel P) y)
  rw [←e];exact sameSelf x.val
theorem faceCard {N : MapData} {e : D N} (r : SameMarked M N d e) :
    (orbit (face M) (M.flip d)).card=(orbit (face N) (N.flip e)).card := by
  obtain ⟨f,h,g,rfl⟩ := r
  have a : (orbit (face M) (M.flip d)).image f=orbit (face N) (N.flip (f d)) := by
    ext x
    rw [mem_image,orb,←h]
    constructor
    · rintro ⟨z,m,rfl⟩
      obtain ⟨i,rfl⟩ := (orb.mp m).exists_nat_pow_eq
      rw [show f (((face M)^i) (M.flip d))=along N (f (M.flip d)) i from walkIso f h g _ _]
      exact sameCycle_pow_right.mpr SameCycle.rfl
    intro m
    obtain ⟨i,rfl⟩ := m.exists_nat_pow_eq
    exact ⟨along M (M.flip d) i,orb.mpr (sameCycle_pow_right.mpr SameCycle.rfl),walkIso f h g _ _⟩
  rw [←a,card_image_of_injective _ f.injective]

def Bad (a b c d : ℕ) (z : Mark) := Plain 2 (W a b c d) z ∧ ¬Clear z.map z.dart a
theorem clearCongr (g : SameMarked y.map z.map y.dart z.dart) :
    Clear y.map y.dart a ↔ Clear z.map z.dart a := by
  unfold Clear six
  exact forall_congr' fun i => forall_congr' fun _ => by rw [faceCard ((alongIso (2*i)).mpr g)]

noncomputable def forget {P R : Mark → Prop} (h : ∀ x, R x → P x) :
    MarkedClasses R → MarkedClasses P :=
  Quot.lift (fun x => Quot.mk (rel P) ⟨x.val,h _ x.property⟩)
    (fun x y g => Quot.sound (r:=rel P) (a:=⟨x.val,h _ x.property⟩) (b:=⟨y.val,h _ y.property⟩) g)
theorem forgetInj {R : Mark → Prop} (h : ∀ x, R x → P x) : Function.Injective (forget h) := by
  intro x y
  refine Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => ?_
  rename_i a b;intro g
  exact Quot.sound ((classesEq (P:=P) ⟨a.val,h _ a.property⟩ ⟨b.val,h _ b.property⟩).mp g)
noncomputable def partition4 (a b c d : ℕ) :
    Q4 a b c d ≃ MarkedClasses (Bad a b c d) ⊕
      MarkedClasses (ClearWord 2 a (side b ++ side c ++ side d)) := by
  let F : ∀ x, Bad a b c d x → Plain 2 (W a b c d) x := fun _ h => h.1
  let G : ∀ x, ClearWord 2 a (side b ++ side c ++ side d) x → Plain 2 (W a b c d) x := fun _ h => h.1
  have dis (x : MarkedClasses (Bad a b c d)) (y : MarkedClasses (ClearWord 2 a (side b ++ side c ++ side d))) :
      forget F x ≠ forget G y := by
    refine Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => ?_
    rename_i u v;intro h
    exact u.property.2 ((clearCongr (y:=u.val) (z:=v.val) ((classesEq (P:=Plain 2 (W a b c d))
      ⟨u.val,u.property.1⟩ ⟨v.val,v.property.1⟩).mp h)).mpr v.property.2)
  symm
  apply Equiv.ofBijective (Sum.elim (forget F) (forget G))
  constructor
  · rintro (x|x) (y|y) g
    · exact congrArg Sum.inl (forgetInj F g)
    · exact (dis x y g).elim
    · exact (dis y x g.symm).elim
    · exact congrArg Sum.inr (forgetInj G g)
  intro x;refine Quot.inductionOn x ?_
  intro u
  by_cases h : Clear u.val.map u.val.dart a
  · exact ⟨.inr (Quot.mk _ ⟨u.val,u.property,h⟩),rfl⟩
  · exact ⟨.inl (Quot.mk _ ⟨u.val,u.property,h⟩),rfl⟩
end Census

end

section
/- Stopped -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {j l m s : ℕ}
abbrev Halt (a b c d : ℕ) := MarkedClasses (Bad a b c d)
noncomputable def branch (a b c d : ℕ) (B : 0 < b) (D : 0 < d) :
    Q4 a b c d ≃ Halt a b c d ⊕ Q4 (a+1) (b-1) c (d-1) := by
  refine (partition4 a b c d).trans (Equiv.sumCongr (Equiv.refl _) ?_)
  simpa [Q4,W,Nat.sub_add_cancel B,Nat.sub_add_cancel D] using
    oneSideEquiv 2 (d-1) a (b-1) (n:=1) (v:=side c) ⟨[c],rfl,by simp⟩
noncomputable def lastFirst (a b c d : ℕ) : Q4 a b c d ≃ Q4 d a b c := (spin _ _ _ _).symm
noncomputable def atCorner (h : 0 < n) :
    Q4 n 0 n n ≃ Halt n n 0 n ⊕ Q4 (n-1) 0 (n-1) (n+1) :=
  (lastFirst _ _ _ _).trans ((branch _ _ _ _ h h).trans (Equiv.sumCongr (Equiv.refl _) (spin _ _ _ _)))
noncomputable def insidePair (J : 0 < j) (K : 0 < k) (N : 0 < n) :
    Q4 j k n n ≃ (Halt n n j k ⊕ Halt (n-1) j (k-1) (n+1)) ⊕ Q4 (j-1) (k-1) n n := by
  have e : Q4 (n-1) j (k-1) (n+1) ≃ Halt (n-1) j (k-1) (n+1) ⊕ Q4 (j-1) (k-1) n n := by
    refine (branch _ _ _ _ J (by omega)).trans (Equiv.sumCongr (Equiv.refl _) ?_)
    rw [Nat.sub_add_cancel N]
    exact spin _ _ _ _
  exact (spin _ _ _ _).trans ((spin _ _ _ _).trans ((branch _ _ _ _ N K).trans
    ((Equiv.sumCongr (Equiv.refl _) ((spin _ _ _ _).trans e)).trans (Equiv.sumAssoc _ _ _).symm)))

def exits (n a : ℕ) : Type := if a=0 then Halt n n 0 n
  else Halt n n (n-a) a ⊕ Halt (n-1) (n-a) (a-1) (n+1)
noncomputable def splitNow (h : 0 < n) (u : 2*a ≤ n) :
    full oriented4 n a False ≃ exits n a ⊕ outer oriented4 n a False := by
  unfold full outer exits oriented4
  by_cases l : a=0
  · subst a;rw [if_pos rfl,if_pos rfl];exact atCorner h
  rw [if_neg l,if_neg l]
  exact insidePair (by omega) (by omega) h
noncomputable def oneStep (h : 0 < n) (u : 2*a ≤ n) :
    full oriented4 n a False ≃ exits n a ⊕ full oriented4 (Peel.down n a) (a-1) False :=
  (splitNow h u).trans (Equiv.sumCongr (Equiv.refl _) (shrink actualRows n a False h ⟨u,False.elim⟩))

structure Signatures : Prop where
  corner : ∀ n, 0 < n → Nonempty (Halt n n 0 n ≃ Fin n)
  early : ∀ j k, 0 < k → 0 < j → Nonempty (Halt (j+k) (j+k) j k ≃ Fin (k+1))
  late : ∀ j k, 0 < k → 0 < j → Nonempty (Halt (j+k-1) j (k-1) (j+k+1) ≃ Fin (j-1))
theorem stopNow (S : Signatures) : StopLaw oriented4 := by
  intro n a h u
  suffices e : Nonempty (exits n a ≃ Fin n) by
    exact ⟨(splitNow h u).trans (Equiv.sumCongr e.some (Equiv.refl _))⟩
  unfold exits
  by_cases g : a=0
  · rw [if_pos g];exact S.corner n h
  rw [if_neg g]
  obtain ⟨f⟩ := S.early (n-a) a (by omega) (by omega)
  obtain ⟨t⟩ := S.late (n-a) a (by omega) (by omega)
  rw [Nat.sub_add_cancel (show a ≤ n by omega)] at f t
  exact ⟨(Equiv.sumCongr f t).trans (finSumFinEquiv.trans (finCongr (by omega)))⟩
end Census

end

section
/- Sites -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k r t u : ℕ} {w : List ℕ}
theorem undoAny (s : Cut2 M N a b) (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord N (s.i x)=side j ++ side k ++ w) : boundaryWord M x=side (j+k) ++ w := by
  have t : boundaryWord N (s.i x)=side j ++ [2] ++ (pairs k ++ w) := by
    rw [u];simp [side,pairs]
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,s.perimeter,List.length_append,
    List.length_append,len,List.length_singleton] at l
  have l' : (outside M).card=2*j+1+(pairs k ++ w).length := by omega
  rw [s.insertWord o m l'] at t
  have r : (readAt (levels M x) 0 (2*j+1)).length=(side j).length := by simp [readAt,len]
  have z := List.append_inj_left t (by simp [r])
  have y := List.append_inj_right t (by simp [r])
  rw [fullRead,l',splitRead,Nat.zero_add,List.append_inj_left z r,y]
  simp only [pairs,side,List.replicate_add,List.flatten_append,List.cons_append,
    List.append_assoc]

theorem iffAny (s : Cut2 M N a b) :
    At M a j (side (j+k) ++ w) ↔ At N (s.i a) j (side j ++ side k ++ w) := by
  constructor
  · rintro ⟨x,o,m,u⟩
    have l := congrArg List.length u
    simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
    exact ⟨s.i x,s.rim.mpr o,before s o m (by omega),s.splitSide o m u⟩
  · rintro ⟨y,p,v,u⟩
    let x := ((face M)^(2*j)).symm a
    have e : ((face M)^(2*j)) x=a := Equiv.apply_symm_apply _ _
    have o : x ∈ outside M := by
      rw [outside,orb,←sameCycle_pow_right (n:=2*j),e];exact orb.mp s.out
    have l := congrArg List.length u
    simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len,s.perimeter] at l
    have r := ((face N)^(2*j)).injective ((before s o e (by omega)).trans v.symm)
    exact ⟨x,o,e,undoAny s o e (r.symm ▸ u)⟩

def Site4 (j k r t u : ℕ) (z : Mark) :=
  Proper 2 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (W (j+k) r t u) ∧ (orbit (face z.map) (z.map.flip z.dart)).card=5
def Site5 (j k r t u : ℕ) (z : Mark) :=
  Proper 1 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (side j ++ side k ++ (side r ++ side t ++ side u))
theorem seam (g : Proper 1 M) (o : a ∈ outside M)
    (w : At M a j (side j ++ side k ++ (side r ++ side t ++ side u)))
    (no : ¬flat j 0 k r t u) : six M a := by
  have t0 := (interior _ _).mpr (Disk.Output.otherFace g.basic o)
  rcases g.sizes _ t0 with l|l
  · exfalso;apply no;apply balance flatReal
    obtain ⟨x,y,e,v⟩ := w
    obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
    refine ⟨N,s.i x,s.promote g l,s.rim.mpr y,?_⟩
    have m : boundaryWord M x=side (j+0) ++ (side k ++ side r ++ side t ++ side u) := by
      rw [v];simp [List.append_assoc]
    rw [s.splitSide y e m];simp only [List.append_assoc]
  exact l
theorem permit {z : Mark} (g : Site5 j k r t u z) 
    (no : ¬flat j 0 k r t u) : Six 1 z := by
  obtain ⟨h,o,r⟩ := g
  have hex := seam h o r no
  obtain ⟨x,_,m,w⟩ := r
  have l := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
  have v : ∃ w, boundaryWord z.map x=side j ++ (2::2::w) := by
    rw [w];cases k <;> simp [side,List.replicate_succ,List.append_assoc]
  obtain ⟨_,v⟩ := v
  have f := atWord x (2*j+1) (by omega)
  have tt := atWord x (2*j+1+1) (by omega)
  rw [v,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply,m] at f
  rw [v,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,
    pow_succ',mul_apply,pow_succ',mul_apply,m] at tt
  exact ⟨h,o,hex,by omega,(Option.some.inj f.symm),.inr (Option.some.inj tt.symm)⟩

theorem toFive {z : Mark} (h : Site4 j k r t u z) : ∃ y, Site5 j k r t u y ∧ Link z y := by
  obtain ⟨g,o,w,t⟩ := h
  obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
  exact ⟨⟨N,s.i z.dart⟩,⟨s.promote g t,s.mark,(iffAny s).mp w⟩,s,rfl⟩
theorem toFour {z : Mark} (h : Site5 j k r t u z) 
    (no : ¬flat j 0 k r t u) : ∃ x, Site4 j k r t u x ∧ Link x z := by
  obtain ⟨x,⟨g,o,t,_⟩,s,m⟩ := Bisect.back _ (permit h no)
  have v := h.2.2
  rw [←m] at v
  exact ⟨x,⟨g,o,(iffAny s).mpr v,t⟩,s,m⟩

abbrev P5 (j k r t u : ℕ) := MarkedClasses (Plain 1 (side j ++ side k ++ (side r ++ side t ++ side u)))
noncomputable def splitAt4 (no : ¬flat j 0 k r t u) :
    MarkedClasses (Site4 j k r t u) ≃ P5 j k r t u := by
  have e : MarkedClasses (Site4 j k r t u) ≃ MarkedClasses (Site5 j k r t u) :=
    correspond Link (fun _ => toFive) (fun _ h => toFour h no) (fun h g => markedCompat h g)
  refine e.trans ?_
  symm
  apply moveMark (2*j)
  · rintro ⟨M,x⟩ ⟨h,o,v⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),x,o,rfl,v⟩
  · rintro ⟨M,x⟩ ⟨h,_,y,o,m,v⟩
    exact ⟨⟨M,y⟩,⟨h,o,v⟩,congrArg (Mark.mk M) m⟩
end Census

end

section
/- Apart -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {y : D M}
def footprint (M : MapData) (x : D M) : Finset (D M) :=
  {M.flip (face M x), M.flip x, face M (M.flip x)}
theorem follows (h : Local M) (s : degree M (face M x)=2) :
    face M (M.flip (face M x))=M.flip x := by
  change M.turn (M.flip (M.flip (face M x)))=_
  rw [h.inv]
  exact (h.ofTwo s (tailFlip x).symm (h.move _)).1
theorem foot (h : Local M) (s : degree M (face M x)=2) :
    (footprint M x).card=3 ∧ footprint M x ⊆ orbit (face M) (M.flip x) := by
  have f := follows h s
  have e : M.flip (face M x)≠face M (M.flip x) := fun r => h.two_ne _ ((congrArg (face M) r.symm).trans f)
  have m := step (face M) (M.flip (face M x))
  rw [f] at m
  constructor
  · simp [footprint,e,h.next_ne,h.next_ne (M.flip x) |>.symm]
  simp [footprint,insert_subset_iff,orb,m.symm,SameCycle.rfl]
theorem bypass (h : Local M) (o : x ∈ outside M) (r : y ∈ outside M) (n : x≠face M y) :
    face M (M.flip x)≠M.flip y := by
  intro e
  rw [face,mul_apply,h.inv] at e
  apply n
  exact h.faceSimple _ _ ((orb.mp o).symm.trans ((orb.mp r).trans (step _ _)))
    (((step M.turn x).trans (by rw [e];exact tailFlip y)))
theorem cubicOut (h : Local M) (o : y ∈ outside M) (g : degree M y=3) (r : x ∈ outside M) :
    face M (M.flip y)≠M.flip x := by
  intro e
  have k := h.joint (x:=M.flip y) (by rw [Shared,h.inv];exact o) (by rw [e,Shared,h.inv];exact r)
  rw [face,mul_apply,h.inv,←deg_eq (step _ _),g] at k
  contradiction
theorem apart (h : Local M) (o : x ∈ outside M) (r : y ∈ outside M)
    (g : degree M y=3) (s : degree M (face M x)=2) (t : degree M (face M y)=2)
    (i : x≠y) (j : x≠face M y) (k : x≠face M (face M y))
    (p : (orbit (face M) (M.flip x)).card=5) :
    orbit (face M) (M.flip x)≠orbit (face M) (M.flip y) := by
  intro e
  have a : face M x≠y := by intro m;rw [m,g] at s;contradiction
  have b : face M (M.flip x)≠M.flip y := bypass h o r j
  have c : face M (M.flip x)≠M.flip (face M y) :=
    bypass h o (orb.mpr ((orb.mp r).trans (step _ _))) k
  have u := cubicOut h r g o
  have v := cubicOut h r g (x:=face M x) (orb.mpr ((orb.mp o).trans (step _ _)))
  have z : Disjoint (footprint M x) (footprint M y) := by
    simp [footprint,Finset.disjoint_left]
    grind [Equiv.injective]
  obtain ⟨l,m⟩ := foot h s
  obtain ⟨w,f⟩ := foot h t
  rw [←e] at f
  have q := card_le_card (union_subset m f)
  rw [card_union_of_disjoint z,l,w,p] at q
  omega
end Census

end

section
/- Collision -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i l j s : ℕ}
def spot (M : MapData) (x : D M) (i : ℕ) := along M x (2*i)
def struck (M : MapData) (x : D M) (i : ℕ) :=
  (orbit (face M) (M.flip (spot M x i))).card=5
theorem siteDegrees (_o : x ∈ outside M) (w : boundaryWord M x=W a b c s) (m : i ≤ a) :
    degree M (face M (spot M x i))=2 ∧ (0 < i → degree M (spot M x i)=3) := by
  have L := congrArg List.length w
  simp only [W,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  have w' : ∃ v, boundaryWord M x=side i ++ (2::v) := by
    have e : side a=side i ++ pairs (a-i) := by
      conv => lhs;rw [←Nat.add_sub_of_le m]
      simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
    rw [w,W,e,List.append_assoc]
    cases a-i <;> simp [pairs,side,List.replicate_succ]
  obtain ⟨v,r⟩ := w'
  have g := atWord x (2*i+1) (by omega)
  rw [r,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply] at g
  refine ⟨Option.some.inj g.symm,?_⟩
  cases i with
  | zero => omega
  | succ i =>
    intro _
    have t := atWord x (2*(i+1)) (by omega)
    rw [r,endLabel,List.append_assoc,List.getElem?_append_right (by rw [len];omega),len,
      show 2*(i+1)-(2*i+1)=1 by omega] at t
    exact Option.some.inj t.symm
theorem collision (q : Proper 2 M) (o : x ∈ outside M) (w : boundaryWord M x=W a b c s)
    (h : i < l) (k : l ≤ a) (r : struck M x i) (t : struck M x l) :
    flat i (l-i) (a-l) b c s := by
  have L := congrArg List.length w
  simp only [W,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  let y := spot M x i
  let z := spot M x l
  have oy : y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have oz : z ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  obtain ⟨m,cv⟩ := siteDegrees o w k
  have A : y≠z := powersDistinct o (j:=2*l) (i:=2*i) (by omega) (by omega)
  have B : y≠face M z := by
    have g := powersDistinct o (j:=2*l+1) (i:=2*i) (by omega) (by omega)
    rw [pow_succ',mul_apply] at g;exact g
  have C : y≠face M (face M z) := by
    have g := powersDistinct o (j:=2*l+1+1) (i:=2*i) (by omega) (by omega)
    rw [pow_succ',mul_apply,pow_succ',mul_apply] at g;exact g
  have neq := apart q.basic oy oz (cv (by omega)) (siteDegrees o w (by omega : i ≤ a)).1 m A B C r
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic oz
  have pre : along N (f.i x) (2*i)=f.i y := by
    have P (u : ℕ) (g : u≤2*i) : ((face N)^u) (f.i x)=f.i (((face M)^u) x) := by
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [pow_succ',mul_apply,ih (by omega),pow_succ',mul_apply,f.plain _
          (powersDistinct o (j:=2*l) (i:=u) (by omega) (by omega))
          (fun e => f.inn (e ▸ (show ((face M)^u) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o)))))]
    exact P _ le_rfl
  have inn := (interior _ _).mpr (Disk.Output.otherFace q.basic oy)
  have v : (orbit (face N) (N.flip (f.i y))).card=5 := by
    rw [f.flip _ A (fun e => f.inn (e ▸ oy)),←f.liftF,f.changed inn,if_neg neq];exact r
  have g := f.promote q t
  have u := f.rim.mpr o
  obtain ⟨O,⟨e⟩⟩ := Bisect.build g.basic (f.rim.mpr oy)
  apply balance flatReal
  refine ⟨O,e.i (f.i x),e.promote g v,e.rim.mpr u,?_⟩
  have w1 : boundaryWord M x=side (l+(a-l)) ++ (side b ++ side c ++ side s) := by
    rw [Nat.add_sub_of_le k];exact w
  have w2 := f.splitSide o (j:=l) rfl w1
  rw [List.append_assoc (side l),←Nat.add_sub_of_le (le_of_lt h)] at w2
  rw [e.splitSide u pre w2]
  simp only [List.append_assoc,Nat.add_sub_of_le (le_of_lt h)]
end Census

end

section
/- Label -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i l s m : ℕ} {z : Mark}
def Conditions (a b c d e : ℕ) :=
  a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c
def PentUnique := ∀ a b c d e, Conditions a b c d e →
  Nonempty (P5 a b c d e) ∧ Subsingleton (P5 a b c d e)
def endsTogether := ∀ (n : ℕ), 0 < n → ∀ (z : Mark), Plain 2 (W n n 0 n) z →
  struck z.map z.dart n → struck z.map z.dart 0
theorem badHit (h : Bad a b c s z) : ∃ i, i ≤ a ∧ struck z.map z.dart i := by
  obtain ⟨⟨q,o,_⟩,u⟩ := h
  unfold Clear at u
  push Not at u
  obtain ⟨i,l,t⟩ := u
  have g : spot z.map z.dart i ∈ outside z.map := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  exact ⟨i,l,(q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic g))).resolve_right t⟩
theorem asSite (r : Plain 2 (W a b c s) z) (m : i ≤ a) (h : struck z.map z.dart i) :
    Site4 i (a-i) b c s (shift (2*i) z) := by
  refine ⟨r.1,orb.mpr (sameCycle_pow_right.mpr (orb.mp r.2.1)),⟨z.dart,r.2.1,rfl,?_⟩,h⟩
  rw [Nat.add_sub_of_le m];exact r.2.2

theorem hitBound (r : Plain 2 (W a b c s) z) (m : i ≤ a) (h : struck z.map z.dart i) :
    c ≤ a ∧ b ≤ s+i ∧ s ≤ a-i+b := by
  obtain ⟨y,⟨q,_,x,o,_,w⟩,_⟩ := toFive (asSite r m h)
  have e : Real5 i (a-i) b c s := ⟨_,x,q,o,by simpa only [List.append_assoc] using w⟩
  have := bound flatReal pentReal e
  omega

theorem hitFiber (P : PentUnique) (m : i ≤ a) (t : Conditions i (a-i) b c s)
    (e : ¬flat i 0 (a-i) b c s) :
    (∃ z : Subtype (Bad a b c s), struck z.val.map z.val.dart i) ∧
    ∀ x y : Subtype (Bad a b c s), struck x.val.map x.val.dart i → struck y.val.map y.val.dart i →
      rel (Bad a b c s) x y := by
  obtain ⟨⟨v⟩,q⟩ := P _ _ _ _ _ t
  let E := splitAt4 e
  constructor
  · let Y := E.symm v
    refine Quot.inductionOn Y ?_
    rintro ⟨⟨M,d⟩,p,_,⟨x,o,l,w⟩,g⟩
    change ((face M)^(2*i)) x=d at l
    change (orbit (face M) (M.flip d)).card=5 at g
    rw [←l] at g
    rw [Nat.add_sub_of_le m] at w
    refine ⟨⟨⟨M,x⟩,⟨p,o,w⟩,?_⟩,g⟩
    intro h
    have u := h i m
    change (orbit (face M) (M.flip (((face M)^(2*i)) x))).card=5 at g
    exact (by omega : (5:ℕ)≠6) (g.symm.trans u)
  intro x y A B
  let u : Subtype (Site4 i (a-i) b c s) := ⟨_,asSite x.property.1 m A⟩
  let w : Subtype (Site4 i (a-i) b c s) := ⟨_,asSite y.property.1 m B⟩
  have l : rel _ u w := (classesEq u w).mp (E.injective (q.elim _ _))
  exact pullMark (2*i) l

theorem byLabels (P : PentUnique) (f : Fin m → ℕ)
    (valid : ∀ r, f r ≤ a ∧ Conditions (f r) (a-f r) b c s ∧ ¬flat (f r) 0 (a-f r) b c s)
    (cover : ∀ z, Bad a b c s z → ∃ r, struck z.map z.dart (f r))
    (unique : ∀ z, Bad a b c s z → ∀ r t, struck z.map z.dart (f r) → struck z.map z.dart (f t) → r=t) :
    Nonempty (Halt a b c s ≃ Fin m) := by
  let A := Bad a b c s
  have H (r : Fin m) := hitFiber P (valid r).1 (valid r).2.1 (valid r).2.2
  let F (r : Fin m) := (H r).1.choose
  have g (r : Fin m) : struck (F r).val.map (F r).val.dart (f r) := (H r).1.choose_spec
  refine ⟨(Equiv.ofBijective (fun r => Quot.mk (rel A) (F r)) ⟨?_,?_⟩).symm⟩
  · intro r t e
    have u := (classesEq (F r) (F t)).mp e
    apply unique _ (F r).property _ _ (g r)
    exact (faceCard ((alongIso (2*f t)).mpr u)).trans (g t)
  · intro y
    refine Quot.inductionOn y ?_
    intro v
    obtain ⟨r,h⟩ := cover _ v.property
    exact ⟨r,Quot.sound ((H r).2 _ _ (g r) h)⟩
end Census

end

section
/- CountExits -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {s i l : ℕ}
variable {z : Mark}
theorem collisionBound (g : Bad a b c s z) (i l : ℕ) (h : i < l) (m : l ≤ a)
    (A : struck z.map z.dart i) (B : struck z.map z.dart l) :
    i+s=a-l+b ∧ a-i=c+s := by
  have t := collision g.1.1 g.1.2.1 g.1.2.2 h m A B
  unfold flat at t;omega

theorem signatures (P : PentUnique) (E : endsTogether) : Signatures where
  corner n h := by
    apply byLabels P (fun r : Fin n => r.val)
    · intro r;unfold Conditions flat;omega
    · intro z g
      obtain ⟨i,m,e⟩ := badHit g
      by_cases u : i=n
      · subst i;exact ⟨⟨0,h⟩,E n h z g.1 e⟩
      exact ⟨⟨i,by omega⟩,e⟩
    intro z g r t A B
    apply Fin.ext
    rcases lt_trichotomy r.val t.val with u|u|u
    · have := collisionBound g _ _ u (by omega) A B;omega
    · exact u
    · have := collisionBound g _ _ u (by omega) B A;omega
  early j k h y := by
    apply byLabels P (fun r : Fin (k+1) => j+r.val)
    · intro r;unfold Conditions flat;omega
    · intro z g
      obtain ⟨i,m,e⟩ := badHit g
      have := hitBound g.1 m e
      exact ⟨⟨i-j,by omega⟩,by simpa [Nat.add_sub_of_le (by omega : j ≤ i)] using e⟩
    intro z g r t A B
    apply Fin.ext
    rcases lt_trichotomy (j+r.val) (j+t.val) with u|u|u
    · have := collisionBound g _ _ u (by omega) A B;omega
    · omega
    · have := collisionBound g _ _ u (by omega) B A;omega
  late j k h y := by
    apply byLabels P (fun r : Fin (j-1) => r.val)
    · intro r;unfold Conditions flat;omega
    · intro z g
      obtain ⟨i,m,e⟩ := badHit g
      have := hitBound g.1 m e
      exact ⟨⟨i,by omega⟩,e⟩
    intro z g r t A B
    apply Fin.ext
    rcases lt_trichotomy r.val t.val with u|u|u
    · have := collisionBound g _ _ u (by omega) A B;omega
    · exact u
    · have := collisionBound g _ _ u (by omega) B A;omega
end Census

end

section
/- Force -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem forceZero (q : Proper 1 M) (o : x ∈ outside M)
    (w : boundaryWord M x=side n ++ (side 1 ++ (side n ++ side 0) ++ side (n+1))) :
    (orbit (face M) (M.flip x)).card=5 := by
  by_cases g : Clear M x n
  · have h := deleteSide (n:=2) (v:=side n ++ side 0) (c:=0) (a:=n)
      ⟨[n,0],rfl,by simp⟩ q o w g
    obtain ⟨N,y,r,s,t⟩ := h
    have f : Real5 (n+1) 0 n 0 n := ⟨N,y,r,s,by simpa only [List.append_assoc] using t⟩
    have := pentIneq f;omega
  unfold Clear at g;push Not at g
  obtain ⟨i,h,r⟩ := g
  have y : along M x (2*i) ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have t := (q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic y))).resolve_right r
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic y
  have e : Real6 i (n-i) 1 n 0 (n+1) := by
    refine ⟨_,f.i x,f.promote q t,f.rim.mpr o,?_⟩
    have z : boundaryWord M x=side (i+(n-i)) ++ (side 1 ++ (side n ++ side 0) ++ side (n+1)) := by
      rw [Nat.add_sub_of_le h];exact w
    rw [f.splitSide o rfl z];simp only [List.append_assoc]
  have a := balance flatReal e
  unfold flat at a
  have : i=0 := by omega
  subst i;exact t

theorem preserve4 (q : Proper 1 M) (o : d ∈ outside M) (s : Smooth v) (h : six M d)
    (w : boundaryWord M d=[3,2,2,2,3] ++ v) (i : ℕ) (l : i ≤ v.length) :
    ∃ (N : MapData) (y : D N), Proper 1 N ∧ y ∈ outside N ∧ boundaryWord N y=[2,3,2] ++ v ∧
      edgeSize N y (2+i)=edgeSize M d (4+i) := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have j : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  have L : legal 4 [] := ⟨by decide,by decide,by simp⟩
  have a := largeOf q o L j h trivial w
  obtain ⟨⟨N,y⟩,b,r⟩ := AddHex.down L (safeRest s j) a
  have z := a.2.2.1
  change (outside M).card=4+[].sum+(v.length+1) at z
  have t := sameEdge r a.2.1 i (by change 4+[].sum+i < (outside M).card;omega)
  rw [AddHex.hexShapeTarget L (by omega)] at b
  obtain ⟨g,u,k,A,e,m,r',v'⟩ := b
  change [4]=k::A at e;cases e
  change u=y at r'
  change edgeSize N y (2+i)=edgeSize M d (4+i) at t
  rw [←r'] at t
  rw [Nat.add_sub_cancel,j] at v'
  exact ⟨N,u,g,m,v',t⟩
end Census

end

section
/- Corner -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem cornerFive (q : Proper 1 M) (o : x ∈ outside M)
    (w : boundaryWord M x=side (n+1) ++ side 0 ++ (side (n+1) ++ side 0 ++ side (n+1))) :
    (orbit (face M) (M.flip x)).card=5 := by
  let A := side n ++ [2]
  let U := pairs n ++ side 0 ++ side (n+1)
  let d := along M x A.length
  have H : A.length=2*(n+1) := by simp [A,len];omega
  have y : d ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have f : six M d := by
    have g := (q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic y)))
    rcases g with t|t
    · obtain ⟨N,⟨b⟩⟩ := Bisect.build q.basic y
      have l : Real6 (n+1) 0 0 (n+1) 0 (n+1) := by
        refine ⟨_,b.i x,b.promote q t,b.rim.mpr o,?_⟩
        have p : ((face M)^(2*(n+1))) x=d := by rw [←H];rfl
        have k : boundaryWord M x=side (n+1+0) ++ (side 0 ++ side (n+1) ++ side 0 ++ side (n+1)) := by
          simpa [List.append_assoc] using w
        rw [b.splitSide o p k];simp only [List.append_assoc]
      have := balance flatReal l;unfold flat at this;omega
    exact t
  have u : boundaryWord M x=A ++ ([3,2,2,2,3] ++ U) := by
    rw [w]
    have j : side (n+1)=A ++ [3] := by rw [endLabel];simp [A,List.append_assoc]
    conv => lhs;lhs;lhs;rw [j]
    unfold U
    rw [←AddHex.triple (Nat.succ_pos n)]
    simp [List.append_assoc,show side 0=[2] from rfl]
  have r : boundaryWord M d=[3,2,2,2,3] ++ (U ++ A) := by
    simpa only [List.append_assoc] using rollWord o u
  have B : Smooth (U ++ A) := by
    simp only [U,A,List.append_assoc]
    exact addPairs _ (addSide _ (addSide _ (addSide _ endTwo)))
  obtain ⟨N,z,g,v,e,t⟩ := preserve4 q y B f r (1+U.length) (by simp [A];omega)
  have R : boundaryWord N z=([2,3,2] ++ U) ++ A := by simp only [e,List.append_assoc]
  let x' := along N z ([2,3,2] ++ U).length
  have a : x' ∈ outside N := orb.mpr (sameCycle_pow_right.mpr (orb.mp v))
  have L : boundaryWord N x'=side n ++ (side 1 ++ (side n ++ side 0) ++ side (n+1)) := by
    have m := rollWord v R
    change boundaryWord N x'=_ at m
    rw [m]
    simp [A,U,List.append_assoc,show side n=2::pairs n from rfl,show side 1=[2,2,3] from rfl]
  have hit := forceZero g a L
  have c := congrArg List.length u
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append] at c
  have z1 : along N z (2+(1+U.length))=x' := by
    apply congrArg (along N z)
    conv => rhs; rw [List.length_append]
    change 2+(1+U.length)=3+U.length;omega
  have z2 : along M d (4+(1+U.length))=x := by
    unfold d;rw [chain,show A.length+(4+(1+U.length))=(outside M).card by rw [c];simp;omega,lap o]
  rw [edgeSize,edgeSize,z1,z2] at t
  exact t.symm.trans hit

theorem cornerRule : endsTogether := by
  rintro (_|n) h ⟨M,x⟩ ⟨q,o,w⟩ t
  · omega
  let d := spot M x (n+1)
  have y : d ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic y
  change Proper 2 M at q
  change x ∈ outside M at o
  change boundaryWord M x=W (n+1) (n+1) 0 (n+1) at w
  have L := congrArg List.length w
  simp only [W,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  have z : boundaryWord M x=side (n+1+0) ++ (side (n+1) ++ side 0 ++ side (n+1)) := w
  have m := cornerFive (n:=n) (f.promote q t) (f.rim.mpr o) (f.splitSide o rfl z)
  have A : x≠d := powersDistinct o (i:=0) (j:=2*(n+1)) (by omega) (by omega)
  have inn := (interior _ _).mpr (Disk.Output.otherFace q.basic o)
  rw [f.flip _ A (fun e => f.inn (e ▸ o)),←f.liftF,f.changed inn] at m
  have p := q.sizes _ inn
  change (orbit (face M) (M.flip x)).card=5
  split at m <;> omega

theorem quadraticViaPent (P : PentUnique) {j k : ℕ} (n : 0 < j+k) (h : k ≤ j) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=(j+k+1)^2/4-((j-k)^2+3)/12 :=
  onlyStop (stopNow (signatures P cornerRule)) n h
end Census

end

section
/- Six -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x : D M} {j k r t u v : ℕ}
theorem flatSix (h : Proper 0 M) (o : x ∈ outside M) : six M x := by
  have m := (interior _ _).mpr (Disk.Output.otherFace h.basic o)
  rcases h.sizes _ m with e|e
  · have f := card_pos.mpr (show ((inside M).filter (fun F => F.card=5)).Nonempty from
      ⟨_,mem_filter.mpr ⟨m,e⟩⟩)
    rw [h.count] at f;omega
  exact e
theorem pentZero (h : Proper 1 M) (o : x ∈ outside M) (w : boundaryWord M x=[2,2,2,2,2]) :
    (orbit (face M) (M.flip x)).card=5 := by
  have l := congrArg List.length w
  simp [boundaryWord] at l
  have t (y : D M) (b : y ∈ outside M) : degree M y=2 := by
    obtain ⟨i,r,rfl⟩ := enumerate o b
    have e := atWord x i r
    rw [w] at e
    have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases z with j|j|j|j|j <;> subst i <;> exact Option.some.inj e.symm
  have f : orbit (face M) (M.flip x) ⊆ (outside M).image M.flip := by
    intro z hz
    obtain ⟨i,rfl⟩ := (orb.mp hz).exists_nat_pow_eq
    clear hz
    induction i with
    | zero => exact mem_image.mpr ⟨x,o,by simp⟩
    | succ i ih =>
      obtain ⟨y,a,e⟩ := mem_image.mp ih
      let d := (face M)⁻¹ y
      have m : face M d=y := Equiv.apply_symm_apply _ _
      have r : d ∈ outside M := orb.mpr (sameCycle_apply_right.mp (by rw [m];exact orb.mp a))
      refine mem_image.mpr ⟨d,r,?_⟩
      rw [pow_succ',mul_apply,←e,←m]
      symm
      change M.turn (M.flip (M.flip (face M d)))=_
      rw [h.basic.inv]
      exact (h.basic.ofTwo (by rw [m];exact t y a) (tailFlip d).symm (h.basic.move _)).1
  have z := (card_le_card f).trans card_image_le
  have v := h.sizes _ ((interior _ _).mpr (Disk.Output.otherFace h.basic o))
  omega

def PentStart (j k r t u v : ℕ) (z : Mark) :=
  Proper 1 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (side (j+k) ++ (side r ++ side t ++ side u ++ side v)) ∧ (orbit (face z.map) (z.map.flip z.dart)).card=5
def SixTarget (j k r t u v : ℕ) (z : Mark) :=
  Proper 0 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (side j ++ side k ++ (side r ++ side t ++ side u ++ side v))
theorem allowedSix {z : Mark} (g : SixTarget j k r t u v z) 
    : Six 0 z := by
  obtain ⟨h,o,r⟩ := g
  have hex := flatSix h o
  obtain ⟨x,_,m,w⟩ := r
  have l := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
  have v : ∃ w, boundaryWord z.map x=side j ++ (2::2::w) := by
    rw [w];cases k <;> simp [side,List.replicate_succ,List.append_assoc]
  obtain ⟨_,v⟩ := v
  have f := atWord x (2*j+1) (by omega)
  have tt := atWord x (2*j+1+1) (by omega)
  rw [v,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply,m] at f
  rw [v,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,
    pow_succ',mul_apply,pow_succ',mul_apply,m] at tt
  exact ⟨h,o,hex,by omega,(Option.some.inj f.symm),.inr (Option.some.inj tt.symm)⟩

theorem raiseFive {z : Mark} (h : PentStart j k r t u v z) : ∃ y, SixTarget j k r t u v y ∧ Link z y := by
  obtain ⟨g,o,w,t⟩ := h
  obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
  exact ⟨⟨N,s.i z.dart⟩,⟨s.promote g t,s.mark,(iffAny s).mp w⟩,s,rfl⟩
theorem lowerSix {z : Mark} (h : SixTarget j k r t u v z) 
    : ∃ x, PentStart j k r t u v x ∧ Link x z := by
  obtain ⟨x,⟨g,o,t,_⟩,s,m⟩ := Bisect.back _ (allowedSix h)
  have v := h.2.2
  rw [←m] at v
  exact ⟨x,⟨g,o,(iffAny s).mpr v,t⟩,s,m⟩

abbrev H6 (j k r t u v : ℕ) := MarkedClasses (Plain 0 (side j ++ side k ++ (side r ++ side t ++ side u ++ side v)))
noncomputable def splitAt5 :
    MarkedClasses (PentStart j k r t u v) ≃ H6 j k r t u v := by
  have e : MarkedClasses (PentStart j k r t u v) ≃ MarkedClasses (SixTarget j k r t u v) :=
    correspond Link (fun _ => raiseFive) (fun _ h => lowerSix h) (fun h g => markedCompat h g)
  refine e.trans ?_
  symm
  apply moveMark (2*j)
  · rintro ⟨M,x⟩ ⟨h,o,v⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),x,o,rfl,v⟩
  · rintro ⟨M,x⟩ ⟨h,_,y,o,m,v⟩
    exact ⟨⟨M,y⟩,⟨h,o,v⟩,congrArg (Mark.mk M) m⟩
end Census

end

section
/- Strict -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {j r s t : ℕ}
def UniqueClass (X : Type) := Nonempty X ∧ Subsingleton X
theorem carry {X Y : Type} (f : X ≃ Y) (g : UniqueClass Y) : UniqueClass X :=
  ⟨⟨f.symm g.1.some⟩,⟨fun _ _ => f.injective (g.2.elim _ _)⟩⟩
def HexUnique := ∀ a b c d e f, flat a b c d e f → UniqueClass (H6 a b c d e f)
def V (a b c d e : ℕ) := side a ++ (side b ++ side c ++ side d ++ side e)
theorem hitEq (q : Proper 1 M) (o : x ∈ outside M) (w : boundaryWord M x=V a b c r s)
    (g : ¬Clear M x a) : ∃ i, i ≤ a ∧ struck M x i ∧ flat i (a-i) b c r s := by
  unfold Clear at g;push Not at g
  obtain ⟨i,h,k⟩ := g
  have y : along M x (2*i) ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have t := (q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic y))).resolve_right k
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic y
  refine ⟨i,h,t,balance flatReal ?_⟩
  refine ⟨_,f.i x,f.promote q t,f.rim.mpr o,?_⟩
  have z : boundaryWord M x=side (i+(a-i)) ++ (side b ++ side c ++ side r ++ side s) := by
    rw [Nat.add_sub_of_le h];exact w
  rw [f.splitSide o rfl z];simp only [List.append_assoc]

theorem eqPent (H : HexUnique) (F : flat j k b c r s)
    (g : ∀ (M : MapData) (x : D M), Proper 1 M → x ∈ outside M →
      boundaryWord M x=V (j+k) b c r s → struck M x j) :
    UniqueClass (P5 (j+k) b c r s) := by
  have f : MarkedClasses (Plain 1 (V (j+k) b c r s)) ≃ MarkedClasses (PentStart j k b c r s) := by
    apply moveMark (2*j)
    · rintro ⟨M,x⟩ ⟨q,o,w⟩
      exact ⟨q,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),⟨x,o,rfl,w⟩,g M x q o w⟩
    · rintro ⟨M,x⟩ ⟨q,_,⟨y,o,m,w⟩,_⟩
      exact ⟨⟨M,y⟩,⟨q,o,w⟩,congrArg (Mark.mk M) m⟩
  simpa only [P5,V,List.append_assoc] using carry (f.trans splitAt5) (H _ _ _ _ _ _ F)

theorem pentStep (H : HexUnique) (h : Conditions a b c r s) (B : 0 < b) (S : 0 < s)
    (ih : Conditions (a+1) (b-1) c r (s-1) → UniqueClass (P5 (a+1) (b-1) c r (s-1))) :
    UniqueClass (P5 a b c r s) := by
  unfold Conditions at h
  by_cases e : a=c+r
  · let j := b+c-s
    let k := a-j
    have L : j+k=a := by unfold k j;omega
    have f : flat j k b c r s := by unfold flat;omega
    rw [←L]
    apply eqPent H f
    intro M x q o w
    rw [L] at w
    by_cases m : Clear M x a
    · have w' : boundaryWord M x=side a ++ (side (b-1+1) ++ (side c ++ side r) ++ side (s-1+1)) := by
        simpa only [Nat.sub_add_cancel B,Nat.sub_add_cancel S,V,List.append_assoc] using w
      obtain ⟨N,y,g,u,t⟩ := deleteSide (n:=2) (v:=side c ++ side r)
        ⟨[c,r],rfl,by simp⟩ q o w' m
      have d := pentIneq (a:=a+1) (b:=b-1) (c:=c) (d:=r) (e:=s-1)
        ⟨N,y,g,u,by simpa only [List.append_assoc] using t⟩
      omega
    obtain ⟨i,_,g,t⟩ := hitEq q o w m
    unfold flat at t f
    rwa [show j=i by omega]
  have G : Plain 1 (V a b c r s)=ClearWord 1 a (side b ++ side c ++ side r ++ side s) := by
    funext z;apply propext;refine ⟨fun l => ⟨l,?_⟩,fun l => l.1⟩
    by_contra m
    obtain ⟨i,z,_,f⟩ := hitEq l.1 l.2.1 l.2.2 m
    unfold flat at f;omega
  have E := oneSideEquiv 1 (s-1) a (b-1) (n:=2) (v:=side c ++ side r) ⟨[c,r],rfl,by simp⟩
  have y : P5 a b c r s ≃ P5 (a+1) (b-1) c r (s-1) := by
    have D : MarkedClasses (Plain 1 (V a b c r s)) ≃ P5 (a+1) (b-1) c r (s-1) := by
      rw [G]
      simpa only [P5,Nat.sub_add_cancel B,Nat.sub_add_cancel S,List.append_assoc] using E
    simpa only [P5,V,List.append_assoc] using D
  exact carry y (ih (by unfold Conditions;omega))
end Census

end

section
/- InductFive -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {r s : ℕ}
theorem rotate5 (h : UniqueClass (P5 b c r s a)) : UniqueClass (P5 a b c r s) := by
  refine carry ?_ h
  simpa only [P5,List.append_assoc] using rotateClasses 1 (side a) (side b ++ side c ++ side r ++ side s)
theorem pentagonLaw (H : HexUnique) : PentUnique := by
  intro a b c d e h
  change UniqueClass (P5 a b c d e)
  generalize m : a+b+c+d+e=n
  induction n using Nat.strong_induction_on generalizing a b c d e with
  | h n ih =>
    have step (p q r s t : ℕ) (B : 0 < q ∧ 0 < t) (L : p+q+r+s+t=n)
        (w : Conditions p q r s t) : UniqueClass (P5 p q r s t) :=
      pentStep H w B.1 B.2 (fun v => ih _ (by omega : p+1+(q-1)+r+s+(t-1) < n) _ _ _ _ _ v rfl)
    unfold Conditions at h
    by_cases z : n=0
    · have A : a=0 := by omega
      have B : b=0 := by omega
      have C : c=0 := by omega
      have D : d=0 := by omega
      have E : e=0 := by omega
      subst a b c d e
      exact eqPent (j:=0) (k:=0) H (by unfold flat;omega) fun _ _ q o w => pentZero q o w
    have T : (0 < b ∧ 0 < e) ∨ (0 < c ∧ 0 < a) ∨ (0 < d ∧ 0 < b) ∨ (0 < e ∧ 0 < c) ∨ (0 < a ∧ 0 < d) := by omega
    rcases T with t|t|t|t|t
    · exact step a b c d e t m h
    · exact rotate5 (step b c d e a t (by omega) (by unfold Conditions;omega))
    · exact rotate5 (rotate5 (step c d e a b t (by omega) (by unfold Conditions;omega)))
    · exact rotate5 (rotate5 (rotate5 (step d e a b c t (by omega) (by unfold Conditions;omega))))
    · exact rotate5 (rotate5 (rotate5 (rotate5 (step e a b c d t (by omega) (by unfold Conditions;omega)))))
end Census

end

section
/- InductSix -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {r s t : ℕ}
def Ladder := ∀ a, UniqueClass (H6 a 0 0 a 0 0)
theorem rotate6 (h : UniqueClass (H6 b c r s t a)) : UniqueClass (H6 a b c r s t) := by
  refine carry ?_ h
  simpa only [H6,List.append_assoc] using rotateClasses 0 (side a) (side b ++ side c ++ side r ++ side s ++ side t)
theorem hexStep (B : 0 < b) (T : 0 < t) (h : UniqueClass (H6 (a+1) (b-1) c r s (t-1))) :
    UniqueClass (H6 a b c r s t) := by
  have G : Plain 0 (side a ++ (side b ++ (side c ++ side r ++ side s) ++ side t))=
      ClearWord 0 a (side b ++ (side c ++ side r ++ side s) ++ side t) := by
    funext z;apply propext
    exact ⟨fun l => ⟨l,fun _ _ => flatSix l.1 (orb.mpr (sameCycle_pow_right.mpr (orb.mp l.2.1)))⟩,
      fun l => l.1⟩
  have E := oneSideEquiv 0 (t-1) a (b-1) (n:=3) (v:=side c ++ side r ++ side s) ⟨[c,r,s],rfl,by simp⟩
  rw [Nat.sub_add_cancel B,Nat.sub_add_cancel T,←G] at E
  refine carry ?_ h
  simpa only [H6,List.append_assoc] using E

theorem hexagonLaw (L : Ladder) : HexUnique := by
  intro a b c d e f h
  generalize m : a+b+c+d+e+f=n
  induction n using Nat.strong_induction_on generalizing a b c d e f with
  | h n ih =>
    have step (p q r s t u : ℕ) (B : 0 < q ∧ 0 < u) (w : p+q+r+s+t+u=n)
        (g : flat p q r s t u) : UniqueClass (H6 p q r s t u) := by
      unfold flat at g
      exact hexStep B.1 B.2 (ih _ (by omega : p+1+(q-1)+r+s+t+(u-1) < n) _ _ _ _ _ _ (by unfold flat;omega) rfl)
    unfold flat at h
    by_cases T : (0 < b ∧ 0 < f) ∨ (0 < c ∧ 0 < a) ∨ (0 < d ∧ 0 < b) ∨ (0 < e ∧ 0 < c) ∨ (0 < f ∧ 0 < d) ∨ (0 < a ∧ 0 < e)
    · rcases T with t|t|t|t|t|t
      · exact step a b c d e f t m h
      · exact rotate6 (step b c d e f a t (by omega) (by unfold flat;omega))
      · exact rotate6 (rotate6 (step c d e f a b t (by omega) (by unfold flat;omega)))
      · exact rotate6 (rotate6 (rotate6 (step d e f a b c t (by omega) (by unfold flat;omega))))
      · exact rotate6 (rotate6 (rotate6 (rotate6 (step e f a b c d t (by omega) (by unfold flat;omega)))))
      · exact rotate6 (rotate6 (rotate6 (rotate6 (rotate6 (step f a b c d e t (by omega) (by unfold flat;omega))))))
    have E : (b=0 ∧ c=0 ∧ d=a ∧ e=0 ∧ f=0) ∨ (a=0 ∧ c=0 ∧ d=0 ∧ e=b ∧ f=0) ∨
        (a=0 ∧ b=0 ∧ d=0 ∧ e=0 ∧ f=c) := by omega
    rcases E with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    · apply L
    · apply rotate6;apply L
    · apply rotate6;apply rotate6;apply L
end Census

end

section
/- LongLift -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {N : MapData} {y : D N}
def head5 (v : List ℕ) := 3::2::2::2::2::3::v
abbrev WC (p : ℕ) (v : List ℕ) := MarkedClasses (Plain p v)
theorem longRestore (r : Records p d 5 [] y) (b : boundaryWord N y=2::2::v) :
    d ∈ outside M ∧ boundaryWord M d=head5 v := by
  cases r with
  | last w X =>
    have m := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at m
    have l := congrArg List.length b
    simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at l
    have a : (outside M).card=1+v.length+5 := by omega
    have t : readAt (levels M X.frame.y) 1 v.length=v := by
      rw [X.word,replacement,fullRead,a,splitRead _ 0 (1+v.length) 5,Nat.add_sub_cancel,
        List.take_append_of_le_length (by simp [readAt]),
        List.take_of_length_le (by simp [readAt]),splitRead _ 0 1 v.length,Nat.zero_add,oneRead] at b
      exact (List.cons.inj (List.cons.inj b).2).2
    have u : readAt (levels M d) (1+5) v.length=v := by
      refine Eq.trans (equalRead ?_) t
      intro i _
      have f : X.frame.y=along M d 5 := w.end_eq X
      rw [levels,levels,f,chain,Nat.add_assoc,Nat.add_left_comm 1 5 i]
    have e : levels M d (0+5)=3 := w.right
    have f : levels M d 0=3 := w.left
    refine ⟨w.outer,?_⟩
    rw [fullRead,show (outside M).card=1+5+v.length by omega,splitRead,splitRead,Nat.zero_add,Nat.zero_add,
      u,oneRead,f,pieceRead (j:=0) (a:=2) (by decide) e (fun i h l => w.mid i h l)]
    rfl

theorem longExist (q : Proper p M) (o : x ∈ outside M) (e : boundaryWord M x=2::2::v) :
    Nonempty (WC p (head5 v)) := by
  have l := congrArg List.length e
  simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at l
  have g : 1 < (outside M).card := by omega
  have h : (AddHex.path o g).block 0 := by
    have a := atWord x 0 (by omega)
    have b := atWord x 1 g
    rw [e] at a b
    exact ⟨Option.some.inj a.symm,Option.some.inj b.symm,by intros;omega⟩
  obtain ⟨N,y,m,_,⟨i,L,f,r⟩,_⟩ :=
    inverseRow q o g (k:=5) (q:=0) (ks:=[]) (by decide) (by decide) rfl h rfl
  change [5]=i::L at f
  cases f
  obtain ⟨u,w⟩ := longRestore (v:=v) r e
  exact ⟨Quot.mk _ ⟨⟨N,y⟩,m,u,w⟩⟩

theorem trimRecord (q : Proper p M) (o : d ∈ outside M)
    (e : boundaryWord M d=head5 v) (s : Smooth v) :
    ∃ z : Subtype (Plain p (2::2::v)), Records p d 5 [] z.val.dart := by
  obtain ⟨w,r,l⟩ := decodeWord (k:=5) (v:=v) (by decide) o e
  obtain ⟨a,b⟩ := slotLimit q w
  have g := guardSmooth o e (addTwo (addTwo (addTwo (addPair s))))
  obtain ⟨X⟩ := w.cut q (by decide) g (by omega)
  have t : boundaryWord X.K.small X.frame.mark=2::2::v := by
    have j : readAt (levels M X.frame.y) 1 v.length=v := by
      refine Eq.trans (equalRead ?_) r
      intro i _
      have f : X.frame.y=along M d 5 := w.end_eq X
      rw [levels,levels,f,chain,Nat.add_assoc]
    have m : (outside M).card=1+v.length+5 := by omega
    rw [X.word,replacement,fullRead,m,splitRead _ 0 (1+v.length) 5,Nat.add_sub_cancel,
      List.take_append_of_le_length (by simp [readAt]),
      List.take_of_length_le (by simp [readAt]),splitRead _ 0 1 v.length,Nat.zero_add,j,oneRead]
    rfl
  exact ⟨⟨⟨_,X.frame.mark⟩,X.proper,X.marked,t⟩,.last w X⟩

theorem longUnique (s : Smooth v) (H : UniqueClass (WC p (2::2::v))) : UniqueClass (WC p (head5 v)) := by
  constructor
  · obtain ⟨z⟩ := H.1
    refine Quot.inductionOn z ?_
    rintro ⟨⟨M,x⟩,q,o,t⟩;exact longExist q o t
  constructor;intro x y
  refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
  obtain ⟨z,r⟩ := trimRecord a.property.1 a.property.2.1 a.property.2.2 s
  obtain ⟨w,t⟩ := trimRecord b.property.1 b.property.2.1 b.property.2.2 s
  exact Quot.sound (r:=rel _) (a:=a) (b:=b) (reflectRow r t ((classesEq z w).mp (H.2.elim _ _)))
end Census

end

section
/- LineUnique -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def Seed := UniqueClass (H6 0 0 0 0 0 0)
theorem ladderLaw (B : Seed) : Ladder := by
  suffices g : ∀ n, UniqueClass (H6 0 0 n 0 0 n) from fun n => rotate6 (g n)
  intro n;induction n with
  | zero => exact B
  | succ n ih =>
    let v := tailWord n n [2,2]
    have g : UniqueClass (WC 0 (2::2::v)) := by
      refine carry ?_ ih
      have R := rotateClasses 0 ([2,2] ++ pairs n ++ [2,2] ++ side n) [2]
      simpa [WC,H6,v,tailWord,List.append_assoc,show side 0=[2] from rfl,show side n=2::pairs n from rfl] using R
    have e := longUnique (smoothTail (n:=2) (v:=[2,2]) ⟨[0,0],rfl,rfl⟩) g
    refine carry ?_ e
    have l : side 0 ++ side 0 ++ (side (n+1) ++ side 0 ++ side 0 ++ side (n+1)) =
        (2::2::2::2::3::v) ++ [3] := by
      conv => lhs;rhs;rhs;rw [endLabel]
      rw [←AddHex.triple (Nat.succ_pos n)]
      simp [v,tailWord,List.append_assoc,show side 0=[2] from rfl]
    unfold H6
    rw [l]
    exact rotateClasses 0 (2::2::2::2::3::v) [3]

theorem quadraticViaSeed (B : Seed) {j k : ℕ} (n : 0 < j+k) (h : k ≤ j) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=(j+k+1)^2/4-((j-k)^2+3)/12 :=
  quadraticViaPent (pentagonLaw (hexagonLaw (ladderLaw B))) n h
end Census

end

section
/- Polygon -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
namespace Polygon
def fl (i : Fin 12) : Fin 12 := ⟨(i.val+6)%12,by omega⟩
def tu (i : Fin 12) : Fin 12 :=
  if i.val < 6 then ⟨(i.val+5)%6+6,by omega⟩ else ⟨(i.val+1)%6,by omega⟩
abbrev hex : MapData where
  size := 12
  flip := ⟨fl,fl,by unfold Function.LeftInverse;decide,by unfold Function.RightInverse Function.LeftInverse;decide⟩
  turn := ⟨tu,tu,by unfold Function.LeftInverse;decide,by unfold Function.RightInverse Function.LeftInverse;decide⟩
  root := 0
def vtx (i : Fin 12) := if i.val < 6 then i.val else (i.val+1)%6
def half (i : Fin 12) := i.val/6
theorem cycles (r : Equiv.Perm (Fin 12)) (u : Fin 12 → ℕ)
    (a : ∀ i, u (r i)=u i)
    (b : ∀ i j, u i=u j → ∃ k : Fin 6, (r^k.val) i=j) (i j : Fin 12) :
    r.SameCycle i j ↔ u i=u j := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',mul_apply,a];exact ih (sameCycle_pow_right.mpr SameCycle.rfl)
  intro h
  obtain ⟨k,rfl⟩ := b i j h
  exact sameCycle_pow_right.mpr SameCycle.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem vt (i j : Fin 12) : hex.turn.SameCycle i j ↔ vtx i=vtx j :=
  cycles hex.turn vtx (by decide) (by decide) i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem fc (i j : Fin 12) : (face hex).SameCycle i j ↔ half i=half j :=
  cycles (face hex) half (by decide) (by decide) i j
end Polygon
end Census

end

section
/- HexExists -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
namespace Polygon
open Relation Surgery
def fiber (u : Fin 12 → ℕ) (i : Fin 12) := univ.filter fun j => u i=u j
theorem vo : orbit hex.turn=fiber vtx := by
  funext i;ext j;rw [orb,vt];simp [fiber]
theorem fo : orbit (face hex)=fiber half := by
  funext i;ext j;rw [orb,fc];simp [fiber]
theorem reachStep (i : D hex) : ReflTransGen (adjacent hex) i (face hex i) :=
  (ReflTransGen.single (show adjacent hex i (hex.flip i) from .inr rfl)).tail (.inl (step _ _))
theorem reachHalf (i j : D hex) (e : half i=half j) : ReflTransGen (adjacent hex) i j := by
  obtain ⟨k,rfl⟩ := ((fc i j).mpr e).exists_nat_pow_eq
  clear e
  induction k with
  | zero => exact .refl
  | succ k ih => rw [pow_succ',mul_apply];exact ih.trans (reachStep _)
theorem hexConn : Connected hex := by
  have g : ∀ i j : Fin 12, half i=half j ∨ half (fl i)=half j := by decide
  intro i j
  rcases g i j with a|a
  · exact reachHalf _ _ a
  exact (ReflTransGen.single (show adjacent hex i (hex.flip i) from .inr rfl)).trans (reachHalf _ _ a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deg2 (i : D hex) : degree hex i=2 := by
  unfold degree;rw [vo];exact (by decide : ∀ i : Fin 12, (fiber vtx i).card=2) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem properHex : Proper 0 hex := by
  refine ⟨⟨?_,?_,?_,?_,fun i => .inr (deg2 i)⟩,hexConn,?_,?_,?_,?_⟩
  · change ∀ i : Fin 12, fl (fl i)=i;decide
  · intro i;rw [vt];exact (by decide : ∀ i, vtx i≠vtx (fl i)) i
  · intro i j;rw [vt,vt]
    exact (by decide : ∀ i j, vtx i=vtx j → vtx (fl i)=vtx (fl j) → i=j) i j
  · intro i j;rw [fc,vt]
    exact (by decide : ∀ i j, half i=half j → vtx i=vtx j → i=j) i j
  · unfold Euler orbits;rw [vo,fo];decide
  · intro i;refine .inr ⟨deg2 i,?_⟩
    have g : ∀ i : Fin 12, ∃ j, half 0=half j ∧ vtx i=vtx j := by decide
    obtain ⟨j,h,v⟩ := g i
    exact ⟨j,orb.mpr ((fc _ _).mpr h),(vt _ _).mpr v⟩
  · intro F h
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    rw [fo];exact .inr ((by decide : ∀ i : Fin 12, (fiber half i).card=6) z)
  · unfold inside outside orbits;rw [fo];decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem existsHex : Nonempty (H6 0 0 0 0 0 0) := by
  refine ⟨Quot.mk _ ⟨⟨hex,hex.root⟩,properHex,orb.mpr SameCycle.rfl,?_⟩⟩
  change boundaryWord hex hex.root=[2,2,2,2,2,2]
  have c : (outside hex).card=6 := by unfold outside;rw [fo];decide
  simp [boundaryWord,c,deg2,List.range_succ]
end Polygon
end Census

end

section
/- HexOnly -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
namespace Polygon
def send (x : D M) (i : Fin 12) : D M :=
  if i.val < 6 then along M x (i.val%6) else M.flip (along M x (i.val%6))
theorem isoHex (q : Proper 0 M) (o : x ∈ outside M) (w : boundaryWord M x=[2,2,2,2,2,2]) :
    SameMarked hex M hex.root x := by
  have L := congrArg List.length w
  simp [boundaryWord] at L
  have lap6 : along M x 6=x := L ▸ lap o
  have d (i : ℕ) (l : i<6) : degree M (along M x i)=2 := by
    have e := atWord x i (by omega)
    rw [w] at e
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with a|a|a|a|a|a <;>
      subst i <;> exact Option.some.inj e.symm
  have out (i : ℕ) : along M x i ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have nxt (i : ℕ) (l : i<6) : face M (along M x i)=along M x ((i+1)%6) := by
    change face M (((face M)^i) x)=_
    rw [←mul_apply,←pow_succ']
    by_cases h : i+1<6
    · rw [Nat.mod_eq_of_lt h];rfl
    rw [show i+1=6 by omega];exact lap6
  have f (i : Fin 12) : send x (fl i)=M.flip (send x i) := by
    have A : (fl i).val%6=i.val%6 := (by decide : ∀ i,(fl i).val%6=i.val%6) i
    have B : (fl i).val<6 ↔ ¬i.val<6 := (by decide : ∀ i,(fl i).val<6 ↔ ¬i.val<6) i
    simp only [send,A,B]
    split <;> simp_all only [not_false_eq_true,ite_true,q.basic.inv,not_not]
  have g (i : Fin 12) : send x (tu i)=M.turn (send x i) := by
    unfold send
    by_cases h : i.val<6
    · have a := (by decide : ∀ i, i.val<6 → ¬(tu i).val<6 ∧ ((tu i).val%6+1)%6=i.val%6) i h
      rw [if_neg a.1,if_pos h]
      have m := nxt ((tu i).val%6) (by omega)
      rw [a.2] at m
      have z := q.basic.ofTwo (d (i.val%6) (by omega)) (y:=M.flip (along M x ((tu i).val%6)))
        (by rw [←m];exact (tailFlip _).symm) (by rw [←m];exact q.basic.move _)
      exact z.1.symm
    have a := (by decide : ∀ i, ¬i.val<6 → (tu i).val<6 ∧ (tu i).val%6=(i.val%6+1)%6) i h
    rw [if_pos a.1,if_neg h,a.2]
    exact (nxt (i.val%6) (by omega)).symm
  have inj : Function.Injective (send x) := by
    have e (i j : Fin 12) (h : along M x (i.val%6)=along M x (j.val%6)) : i.val%6=j.val%6 :=
      le_antisymm (le_of_not_gt fun t => powersDistinct o (by omega) t h.symm)
        (le_of_not_gt fun t => powersDistinct o (by omega) t h)
    intro i j t
    unfold send at t
    split at t <;> split at t
    · have := e _ _ t;apply Fin.ext;omega
    · exact (Disk.Output.otherFace q.basic (out _) (t ▸ out _)).elim
    · exact (Disk.Output.otherFace q.basic (out _) (t.symm ▸ out _)).elim
    · have := e _ _ (M.flip.injective t);apply Fin.ext;omega
  have sur : Function.Surjective (send x) := by
    intro y
    have walk := q.conn x y
    induction walk with
    | refl => exact ⟨0,rfl⟩
    | @tail a b _ h ih =>
      obtain ⟨i,rfl⟩ := ih
      rcases h with r|rfl
      · by_cases t : send x i=b
        · exact ⟨i,t⟩
        have p : degree M (send x i)=2 := by
          unfold send;split
          · exact d _ (by omega)
          rw [deg_eq (tailFlip _),nxt _ (by omega)];exact d _ (by omega)
        exact ⟨tu i,(g i).trans (q.basic.ofTwo p r t).1⟩
      exact ⟨fl i,f i⟩
  exact ⟨Equiv.ofBijective (send x) ⟨inj,sur⟩,f,g,rfl⟩

theorem singleHex : Seed := by
  refine ⟨existsHex,?_⟩
  let P := Plain 0 [2,2,2,2,2,2]
  let base : Subtype P := ⟨⟨hex,hex.root⟩,properHex,orb.mpr SameCycle.rfl,by
    change boundaryWord hex hex.root=_
    have c : (outside hex).card=6 := by unfold outside;rw [fo];decide
    simp [boundaryWord,c,deg2,List.range_succ]⟩
  have all (z : MarkedClasses P) : Quot.mk (rel P) base=z := by
    refine Quot.inductionOn z ?_
    rintro ⟨⟨M,x⟩,q,o,w⟩
    exact Quot.sound (r:=rel P) (a:=base) (b:=⟨⟨M,x⟩,q,o,w⟩) (isoHex q o w)
  exact ⟨fun x y => (all x).symm.trans (all y)⟩
end Polygon
theorem sixClassification : HexUnique := hexagonLaw (ladderLaw Polygon.singleHex)
theorem fiveClassification : PentUnique := pentagonLaw sixClassification
theorem stopClassification : Signatures := signatures fiveClassification cornerRule
theorem siteQuadratic {j k : ℕ} (n : 0 < j+k) (h : k ≤ j) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=(j+k+1)^2/4-((j-k)^2+3)/12 :=
  quadraticViaPent fiveClassification n h
end Census

end

section
/- AllSites -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {j s : ℕ}
noncomputable def eitherPair (g : 0 < s) (L : a+b < s) :
    Q4 a b s s ≃ Q4 a b (s-1) (s-1) := by
  by_cases A : 0 < a
  · exact paired A L
  have : a=0 := by omega
  subst a
  by_cases B : b=0
  · subst b;exact nilIso _ _ (zeros4 _ _) (zeros4 _ _)
  have e : Q4 0 b s s ≃ Q4 1 (b-1) s (s-1) :=
    peelA (by omega) g (forced flatReal pentReal (by omega))
  have r := peelB (a:=1) (b:=b-1) (c:=s) (d':=s-1) (by omega) g
    (forced flatReal pentReal (by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at r
  exact e.trans r

abbrev Rooted4 (j k : ℕ) := Q4 j k (j+k) (j+k)
noncomputable def lowerBoth (j k : ℕ) :
    Rooted4 (j+1) (k+1) ≃ Fin (j+1+(k+1)) ⊕ Rooted4 j k := by
  let n := j+1+(k+1)
  let e := (stopClassification.early (j+1) (k+1) (by omega) (by omega)).some
  let f := (stopClassification.late (j+1) (k+1) (by omega) (by omega)).some
  refine (insidePair (j:=j+1) (k:=k+1) (n:=n) (by omega) (by omega) (by omega)).trans
    (Equiv.sumCongr ((Equiv.sumCongr e f).trans (finSumFinEquiv.trans (finCongr (by omega)))) ?_)
  have u := (eitherPair (a:=j) (b:=k) (s:=n) (by omega) (by omega)).trans
    (eitherPair (s:=n-1) (by omega) (by omega))
  rw [show n-1-1=j+k by omega] at u;exact u

noncomputable def switchSites : ∀ j k, Rooted4 j k ≃ Rooted4 k j
  | 0,k => by simpa [Rooted4] using lastFirst 0 k k k
  | j+1,0 => by simpa [Rooted4] using spin (j+1) 0 (j+1) (j+1)
  | j+1,k+1 => (lowerBoth j k).trans ((Equiv.sumCongr (finCongr (by omega))
      (switchSites j k)).trans (lowerBoth k j).symm)

noncomputable def identify (h : 0 < j+k) : MarkedClasses (TriAt j k) ≃ Rooted4 j k := by
  simpa only [Rooted4,quad,Q4,W,List.append_assoc] using plainSite h
theorem allQuad (j k : ℕ) :
    Finite (Rooted4 j k) ∧ Nat.card (Rooted4 j k)=((j+k+1)*(j+k+2)+2*j*k)/6 := by
  have g (u v : ℕ) (m : v ≤ u) :
      Finite (Rooted4 u v) ∧ Nat.card (Rooted4 u v)=((u+v+1)*(u+v+2)+2*u*v)/6 := by
    have r := orientedCount actualRows (stopNow stopClassification) (u+v) v (by omega)
    unfold full count at r;rw [Nat.add_sub_cancel,mul_assoc 2 v u,mul_comm v u,←mul_assoc 2 u v] at r
    exact r
  rcases le_total k j with m|m
  · exact g _ _ m
  obtain ⟨q,t⟩ := g _ _ m
  refine ⟨Finite.of_equiv _ (switchSites j k).symm,?_⟩
  rw [Nat.card_congr (switchSites j k),t,add_comm k j,mul_assoc 2 k j,mul_comm k j,←mul_assoc 2 j k]

theorem allMarked (j k : ℕ) (h : 0 < j+k) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=((j+k+1)*(j+k+2)+2*j*k)/6 := by
  have f := (allQuad j k).1
  exact ⟨Finite.of_equiv _ (identify h).symm,(Nat.card_congr (identify h)).trans (allQuad j k).2⟩
end Census

end

section
/- Cover -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem reversed (n : ℕ) : (pairs n).reverse=revPairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairSucc,List.reverse_append,ih]
    simp [revPairs,List.replicate_succ]
theorem sideMirror (n : ℕ) : side n ++ [2,2]=[2,2] ++ (side n).reverse := by
  have e : side n=[2] ++ pairs n := rfl
  rw [e,List.reverse_append,reversed,show [2,2]=[2] ++ [2] from rfl]
  simp only [List.reverse_singleton,List.append_assoc]
  rw [←List.append_assoc ( [2] : List ℕ) (revPairs n),AddHex.switch]
  simp only [List.append_assoc]
theorem orient (h : IsPatch (boundary n) M) (hn : 0 < n) : ∃ x ∈ outside M, boundaryWord M x=boundary n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,x,o,r|r⟩ := h
  · exact ⟨x,o,r⟩
  have f : boundary n ++ [2,2]=[2,2] ++ (boundary n).reverse := by
    simp only [boundary,List.reverse_append,List.append_assoc]
    rw [sideMirror,←List.append_assoc (side n) [2,2],sideMirror,
      List.append_assoc [2,2],←List.append_assoc (side n) [2,2],sideMirror]
    simp only [List.append_assoc]
  obtain ⟨u,e⟩ : ∃ u, boundary n=[2,2] ++ u := by
    cases n with
    | zero => omega
    | succ n => simp [boundary,side,List.replicate_succ]
  rw [e,List.append_assoc] at f
  have t := List.append_cancel_left f
  rw [e,←t] at r
  exact ⟨_,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),(rollWord o r).trans e.symm⟩

theorem cycleWord (o : x ∈ outside M) (w : boundaryWord M x=boundary n) :
    boundaryWord M (along M x (2*n+1))=boundary n := by
  have t := rollWord (u:=side n) (v:=side n ++ side n) o (by simpa [boundary,List.append_assoc] using w)
  rw [len] at t;exact t

theorem relocate (o : x ∈ outside M) (w : boundaryWord M x=boundary n) (r : d ∈ outside M) :
    ∃ y ∈ outside M, boundaryWord M y=boundary n ∧ ∃ i, i≤2*n ∧ along M y i=d := by
  obtain ⟨i,l,e⟩ := enumerate o r
  have g := congrArg List.length w
  simp only [boundaryWord,boundary,List.length_map,List.length_range,List.length_append,len] at g
  by_cases b : i≤2*n
  · exact ⟨x,o,w,i,b,e⟩
  let y := along M x (2*n+1)
  have a : y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have t := cycleWord o w
  by_cases j : i≤2*n+1+2*n
  · refine ⟨y,a,t,i-(2*n+1),by omega,?_⟩
    unfold y;rw [chain,Nat.add_sub_of_le (by omega : 2*n+1 ≤ i),e]
  refine ⟨_,orb.mpr (sameCycle_pow_right.mpr (orb.mp a)),cycleWord a t,i-(2*n+1+ (2*n+1)),by omega,?_⟩
  unfold y
  change along M (along M (along M x (2*n+1)) (2*n+1)) _=d
  rw [chain,chain,←Nat.add_assoc,Nat.add_sub_of_le (by omega : 2*n+1+(2*n+1) ≤ i),e]
end Census

end

section
/- Darts -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem represent (q : IsPatch (boundary n) M) (h : 0 < n) :
    ∃ j : Fin n, ∃ y : D M, TriAt j.val (n-j.val) ⟨M,y⟩ := by
  obtain ⟨r,d,o,F,g,m,t⟩ := fromPatch q
  obtain ⟨x,v,w⟩ := orient q h
  obtain ⟨y,u,z,i,l,e⟩ := relocate v w o
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_erase.mp g).2
  have H : (orbit (face M) (M.flip d)).card=5 :=
    (congrArg Finset.card (sameOrb (orb.mp t))).symm.trans m
  have p (j : ℕ) (b : j < n) (x : D M) (v : x ∈ outside M) (w : boundaryWord M x=boundary n)
      (t : struck M x j) : TriAt j (n-j) ⟨M,spot M x j⟩ :=
    ⟨r,orb.mpr (sameCycle_pow_right.mpr (orb.mp v)),⟨x,v,rfl,by rw [Nat.add_sub_of_le b.le];exact w⟩,t⟩
  by_cases a : i=2*n
  · subst i
    let b := along M y (2*n+1)
    have b' : b ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp u))
    have f := cycleWord u z
    have B : degree M b=2 := degStart (b:=n) (v:=side n ++ side n) b' (by simpa [boundary,List.append_assoc] using f)
    have k : b=face M d := by rw [←e];unfold b along;rw [pow_succ',mul_apply]
    have l := follows r.basic (x:=d) (k ▸ B)
    have j := sameOrb (step (face M) (M.flip (face M d)))
    rw [l,←k] at j
    exact ⟨⟨0,h⟩,_,p 0 h b b' f ((congrArg Finset.card j).trans H)⟩
  let j := i/2
  have b : j < n := by omega
  refine ⟨⟨j,b⟩,_,p j b y u z ?_⟩
  rcases (show i=2*j ∨ i=2*j+1 by omega) with m|m
  · rw [m] at e;rw [←e] at H;exact H
  have f : face M (spot M y j)=d := by
    rw [←e,m];unfold spot along;rw [pow_succ',mul_apply]
  have T : ∃ v, boundaryWord M y=side j ++ (2::v) := by
    have R : side n=side j ++ pairs (n-j) := by
      conv => lhs;rw [←Nat.add_sub_of_le b.le]
      simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
    rw [z,boundary,R]
    cases m' : n-j <;> simp [pairs,List.replicate_succ,List.append_assoc,side]
  obtain ⟨_,T⟩ := T
  have c := congrArg List.length z
  simp only [boundaryWord,boundary,List.length_map,List.length_range,List.length_append,len] at c
  have g := atWord y (2*j+1) (by omega)
  rw [T,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply] at g
  have k := follows r.basic (x:=spot M y j) (Option.some.inj g.symm)
  rw [f] at k
  have v := sameOrb (step (face M) (M.flip d))
  rw [k] at v
  exact (congrArg Finset.card v).symm.trans H
theorem toOfficial {j k : ℕ} {z : Mark} (h : TriAt j k z) : IsPatch (boundary (j+k)) z.map := by
  obtain ⟨q,o,⟨x,v,_,w⟩,m⟩ := h
  have g : Hit z.map := ⟨_,o,_,(interior _ _).mpr (Disk.Output.otherFace q.basic o),m,memOrb _ _⟩
  obtain ⟨a,b,c,d,e,f,r,t,u,l,s,p,_⟩ := toPatch q g
  exact ⟨a,b,c,d,e,f,r,t,u,l,s,p,x,v,.inl w⟩
theorem unroot {N : MapData} {y : D N} (o : x ∈ outside M) (v : y ∈ outside N)
    (g : SameMarked M N x y) : Isomorphic M N := by
  obtain ⟨f,b,c,m⟩ := g
  refine ⟨f,b,.inl ⟨c,?_⟩⟩
  obtain ⟨i,l⟩ := (orb.mp o).exists_nat_pow_eq
  have e : along N (f M.root) i=y := (walkIso f b c _ _).symm.trans ((congrArg f l).trans m)
  have t : (face N).SameCycle (f M.root) y := by
    rw [←e];exact sameCycle_pow_right.mpr SameCycle.rfl
  exact t.trans (orb.mp v).symm
end Census

end

section
/- Finiteness -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
abbrev SitesAll (n : ℕ) := Σ j : Fin n, MarkedClasses (TriAt j.val (n-j.val))
theorem patchAtIndex {j : Fin n} {z : Mark} (g : TriAt j.val (n-j.val) z) : IsPatch (boundary n) z.map := by
  have v := toOfficial g
  rw [Nat.add_sub_of_le j.isLt.le] at v;exact v
def unlabel (n : ℕ) (u : SitesAll n) : Classes (boundary n) :=
  Quot.lift (fun z : Subtype (TriAt u.1.val (n-u.1.val)) =>
    Quot.mk (fun P Q : {M // IsPatch (boundary n) M} => Isomorphic P.val Q.val)
      ⟨z.val.map,patchAtIndex (j:=u.1) z.property⟩)
    (fun x y g => Quot.sound (r:=fun P Q : {M // IsPatch (boundary n) M} => Isomorphic P.val Q.val)
      (a:=⟨x.val.map,patchAtIndex (j:=u.1) x.property⟩) (b:=⟨y.val.map,patchAtIndex (j:=u.1) y.property⟩)
      (unroot x.property.2.1 y.property.2.1 g)) u.2
theorem onto (h : 0 < n) : Function.Surjective (unlabel n) := by
  intro y;refine Quot.inductionOn y ?_
  rintro ⟨M,q⟩
  obtain ⟨j,x,g⟩ := represent q h
  exact ⟨⟨j,Quot.mk _ ⟨⟨M,x⟩,g⟩⟩,rfl⟩
theorem finiteMarks (n : ℕ) : Finite (SitesAll n) := by
  have f (j : Fin n) : Finite (MarkedClasses (TriAt j.val (n-j.val))) :=
    (allMarked _ _ (by omega)).1
  unfold SitesAll;infer_instance
theorem officialFinite (n : ℕ) (h : 0 < n) : Finite (Classes (boundary n)) := by
  have := finiteMarks n
  exact Finite.of_surjective _ (onto h)
end Census

end

section
/- Both -/
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem officialExists (n : ℕ) (h : 0 < n) : Nonempty (Classes (boundary n)) := by
  have y := (stopClassification.corner n h).some.symm ⟨0,h⟩
  have m : Rooted4 n 0 := (atCorner h).symm (.inl y)
  have p : Rooted4 0 n := switchSites n 0 m
  have t : MarkedClasses (TriAt 0 n) := (identify (by omega : 0<0+n)).symm p
  exact ⟨unlabel n ⟨⟨0,h⟩,t⟩⟩
theorem nonemptyFinite : ∀ n : ℕ, 0 < n → Nonempty (Classes (boundary n)) ∧ Finite (Classes (boundary n)) :=
  fun n h => ⟨officialExists n h,officialFinite n h⟩
end Census

end

theorem OMA.solution : OMA.R_oeis_a197988_R1_H1_R1.H1 := by
  exact Census.nonemptyFinite
