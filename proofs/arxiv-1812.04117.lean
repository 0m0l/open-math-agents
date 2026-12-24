import OMAStatements.S_arxiv_1812_04117

/-!
# A discrete Brunn–Minkowski inequality for planar triangulations

Conjecture 1 of K. J. Böröczky, M. Matolcsi, I. Z. Ruzsa, F. Santos and O. Serra,
“Triangulations and a discrete Brunn-Minkowski inequality in the plane”,
https://arxiv.org/abs/1812.04117. We use the boundary and interior
formula for tr from that paper, as in the statement.

We associate a polygonal profile to the successive layers of a set.
Twice its area is tr. The excess of tr(A+B) over tr(A)+tr(B), divided
by two, pays for any monotone path through the grid of the two profiles.
A step earns its length times the other current profile height.

* `Profile.transport` interpolates grid paths along a diagonal, averaging
  the two traversal orders of each rectangle. This yields the geometric
  mean bound on the largest path payment.
* `rim_add` counts the gaps along the oriented supporting faces. This
  proves the gain needed to remove a whole boundary in `peel_credit`.
* A last layer on a line has no further steps. A hollow set of at least
  four points on two parallel lines gets a half step. The corresponding
  bounds `flat_credit` and `thin_credit` follow from parallel row sums.
* Every other hollow layer of size a gets a step of length (a−2)/a to
  height zero. The proof of `hollow_credit` charges boundary sums at
  corners to outgoing edge directions. An injective assignment of
  straight edges to corners gives the extra interior sums needed to
  account for the points strictly between the endpoints.
* `Fits` relates profiles to finite sets. The two estimates combine in
  `finite_bound`. The final lemmas identify supporting lines with the
  frontier of the convex hull using separation.
-/

noncomputable section
namespace TriSum

/-- Successive boundary sizes. Each segment records its starting height
and horizontal length, and ends at the height of the next piece. -/
inductive Profile where
  | tip (a : ℝ)
  | seg (a u : ℝ) (next : Profile)

namespace Profile

def level : Profile → ℝ
  | tip a => a
  | seg a _ _ => a

def depth : Profile → ℝ
  | tip _ => 0
  | seg _ u A => u + depth A

/-- Twice the area under a profile. -/
def mass : Profile → ℝ
  | tip _ => 0
  | seg a u A => u * (a + A.level) + mass A

def steps : Profile → ℕ
  | tip _ => 0
  | seg _ _ A => 1 + steps A

def valid : Profile → Prop
  | tip _ => True
  | seg _ u A => 0 < u ∧ valid A

private def nextCost (a u : ℝ) (A : Profile) (f : Profile → ℝ) : Profile → ℝ
  | tip b => b * (u + depth A)
  | seg b v B => max (u*b + f (seg b v B)) (v*a + nextCost a u A f B)

/-- Largest total payment over grid paths through the two profiles.
Each step earns its length times the other current height. -/
def cost : Profile → Profile → ℝ
  | tip a => fun B => a * B.depth
  | seg a u A => nextCost a u A (cost A)

variable {A B : Profile} {a b u v q r : ℝ}

lemma tip_cost (a : ℝ) (B : Profile) : cost (tip a) B = a * B.depth := rfl

lemma cost_tip (A : Profile) (b : ℝ) : cost A (tip b) = b * A.depth := by
  cases A with
  | tip => simp [cost,depth]
  | seg => rfl

lemma cost_step (a u b v : ℝ) (A B : Profile) :
    cost (seg a u A) (seg b v B) =
      max (u*b + cost A (seg b v B)) (v*a + cost (seg a u A) B) := rfl

lemma cost_comm (A B : Profile) : cost A B = cost B A := by
  induction A generalizing B with
  | tip => rw [tip_cost,cost_tip]
  | seg a u A ih =>
    induction B with
    | tip => rw [tip_cost,cost_tip]
    | seg b v B jh => rw [cost_step,cost_step b,ih,jh,max_comm]

lemma credit (a u : ℝ) (A B : Profile) :
    u*B.level + cost A B ≤ cost (seg a u A) B := by
  cases B with
  | tip b => rw [cost_tip,cost_tip,depth,level]; exact le_of_eq (by ring)
  | seg => rw [cost_step]; exact le_max_left _ _

lemma valid.depth_nonneg (h : A.valid) : 0 ≤ A.depth := by
  induction A with
  | tip => exact le_rfl
  | seg a u A ih =>
    rw [depth]
    exact add_nonneg h.1.le (ih h.2)

/-- The remainder of a first segment after advancing a fraction q. -/
def trim (b v : ℝ) (B : Profile) (q : ℝ) :=
  seg ((1-q)*b + q*B.level) ((1-q)*v) B

lemma trim_cost (A : Profile) (b v : ℝ) (B : Profile) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    cost A (trim b v B q) ≤ (1-q)*cost A (seg b v B)+q*cost A B := by
  have hn := sub_nonneg.mpr hq'
  induction A with
  | tip a =>
    rw [tip_cost,tip_cost,tip_cost]
    simp only [trim,depth]
    exact le_of_eq (by ring)
  | seg a u A ih =>
    unfold trim at ih ⊢
    rw [cost_step]
    apply max_le
    · have h₁ := mul_le_mul_of_nonneg_left (credit a u A (seg b v B)) hn
      have h₂ := mul_le_mul_of_nonneg_left (credit a u A B) hq
      rw [level] at h₁
      linarith
    have h := credit b v B (seg a u A)
    rw [level,cost_comm B,cost_comm (seg b v B)] at h
    linarith [mul_le_mul_of_nonneg_left h hn]

lemma first_steps (A B : Profile) (a b u v : ℝ) :
    u*(b+B.level) + v*(a+A.level) + 2*cost A B ≤ 2*cost (seg a u A) (seg b v B) := by
  have hl := credit a u A (seg b v B)
  have hr := credit b v B (seg a u A)
  rw [level] at hl
  rw [level,cost_comm B,cost_comm (seg b v B)] at hr
  have h := credit b v B A
  rw [cost_comm B,cost_comm (seg b v B)] at h
  linarith [credit a u A B]

lemma first_part (A B : Profile) (a b u v : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    u * (b+(trim b v B q).level) + (q*v) * (a+A.level) + 2*cost A (trim b v B q) ≤
      2*cost (seg a u A) (seg b v B) := by
  have hl := credit a u A (seg b v B)
  rw [level] at hl
  have hp := trim_cost A b v B hq hq'
  rw [show (trim b v B q).level = (1-q)*b + q*B.level by rfl]
  linarith [mul_le_mul_of_nonneg_left (first_steps A B a b u v) hq,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq')]

end Profile
end TriSum
end

noncomputable section
namespace TriSum.Profile
variable {A B : Profile} {a b u v p q : ℝ}

def bound (A B : Profile) (p q : ℝ) :=
  q^2*A.mass + p^2*B.mass ≤ 2*p*q*cost A B

lemma bound.symm (h : bound A B p q) : bound B A q p := by
  unfold bound at *
  rw [cost_comm]
  linarith

lemma add_rectangle (h : bound A B p q) (hp : 0 < p) (hq : 0 < q) (he : u*q = v*p)
    {Z : ℝ} (hc : u*(b+B.level) + v*(a+A.level) + 2*cost A B ≤ 2*Z) :
    q^2*(u*(a+A.level) + A.mass) + p^2*(v*(b+B.level) + B.mass) ≤ 2*p*q*Z := by
  unfold bound at h
  have hh := mul_le_mul_of_nonneg_left hc (mul_pos hp hq).le
  linear_combination h + hh + (q*(a+A.level)-p*(b+B.level))*he

lemma shorter (ha : (seg a u A).valid) (hb : (seg b v B).valid)
    (hp : 0 < p) (hq : 0 < q)
    (hal : (seg a u A).depth*q = (seg b v B).depth*p) (hlt : u*q < v*p)
    (ih : ∀ C, C.steps = (seg b v B).steps → C.valid →
      A.depth*q = C.depth*p → bound A C p q) :
    bound (seg a u A) (seg b v B) p q := by
  let r := u*q / (v*p)
  have h0 := mul_pos hb.1 hp
  have hr : 0 < r := div_pos (mul_pos ha.1 hq) h0
  have hr' : r < 1 := (div_lt_one h0).mpr hlt
  let C := trim b v B r
  have hv : C.valid := ⟨mul_pos (sub_pos.mpr hr') hb.1,hb.2⟩
  have he : u*q = r*v*p := by
    rw [mul_assoc,div_mul_cancel₀ _ h0.ne']
  have hal' : A.depth*q = C.depth*p := by
    simp only [C,trim,depth] at hal ⊢
    linear_combination hal - he
  have h := add_rectangle (ih C rfl hv hal') hp hq he
    (first_part A B a b u v hr.le hr'.le)
  have hmass : (seg b v B).mass = r*v*(b+C.level)+C.mass := by
    simp only [C,trim,level,mass]
    ring
  unfold bound
  rw [hmass,mass]
  exact h

/-- Follow a straight line through the grid. Splitting the longer of the
two current segments allows the two traversal orders of the rectangle to
be averaged, with at least one entire segment consumed at each stage. -/
lemma transport (n : ℕ) (h : A.steps+B.steps ≤ n)
    (ha : A.valid) (hb : B.valid) (hp : 0 < p) (hq : 0 < q)
    (hal : A.depth*q = B.depth*p) : bound A B p q := by
  induction n generalizing A B with
  | zero =>
    cases A <;> cases B <;> simp [steps] at h
    simp [bound,tip_cost,mass,depth]
  | succ n ih =>
    cases A with
    | tip a =>
      cases B with
      | tip b => simp [bound,tip_cost,mass,depth]
      | seg b v B =>
        have hz := mul_pos (add_pos_of_pos_of_nonneg hb.1 (valid.depth_nonneg hb.2)) hp
        rw [depth,depth] at hal
        linarith
    | seg a u A =>
      cases B with
      | tip b =>
        have hz := mul_pos (add_pos_of_pos_of_nonneg ha.1 (valid.depth_nonneg ha.2)) hq
        rw [depth,depth] at hal
        linarith
      | seg b v B =>
        simp only [steps] at h
        rcases lt_trichotomy (u*q) (v*p) with hlt|he|hgt
        · apply shorter ha hb hp hq hal hlt
          intro C hc hv hh
          rw [steps] at hc
          exact ih (by omega) ha.2 hv hh
        · rw [depth,depth] at hal
          have hh : A.depth*q = B.depth*p := by linarith
          exact add_rectangle (ih (by omega) ha.2 hb.2 hh) hp hq he (first_steps A B a b u v)
        · apply bound.symm
          apply shorter hb ha hq hp hal.symm hgt
          intro C hc hv hh
          rw [steps] at hc
          exact (ih (by omega) hv hb.2 hh.symm).symm

theorem geometric_bound (ha : A.valid) (hb : B.valid)
    (hA : 0 < A.depth) (hB : 0 < B.depth)
    (hm : 0 ≤ A.mass) (hn : 0 ≤ B.mass) :
    Real.sqrt A.mass * Real.sqrt B.mass ≤ cost A B := by
  have h := transport _ (le_refl _) ha hb hA hB (mul_comm _ _)
  unfold bound at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A.depth*B.depth by positivity)
  have hs := sq_nonneg (B.depth * Real.sqrt A.mass - A.depth * Real.sqrt B.mass)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hn] at hs
  linarith

end TriSum.Profile
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

abbrev Pt := ℝ × ℝ

def cr (u v : Pt) := u.1 * v.2 - u.2 * v.1
def ip (u v : Pt) := u.1 * v.1 + u.2 * v.2

variable {u v w d e x y z : Pt} {s t : ℝ}

lemma cr_flip (u v : Pt) : cr u v = -cr v u := by unfold cr; ring

@[simp] lemma cr_self (u : Pt) : cr u u = 0 := by unfold cr; ring
@[simp] lemma cr_zero (u : Pt) : cr u 0 = 0 := by simp [cr]
@[simp] lemma zero_cr (u : Pt) : cr 0 u = 0 := by simp [cr]
lemma cr_add (u v w : Pt) : cr u (v+w) = cr u v + cr u w := by
  simp only [cr,Prod.fst_add,Prod.snd_add]; ring
lemma cr_sub (u v w : Pt) : cr u (v-w) = cr u v - cr u w := by
  simp only [cr,Prod.fst_sub,Prod.snd_sub]; ring
lemma add_cr (u v w : Pt) : cr (u+v) w = cr u w + cr v w := by
  simp only [cr,Prod.fst_add,Prod.snd_add]; ring
@[simp] lemma cr_neg (u v : Pt) : cr u (-v) = -cr u v := by
  simp only [cr,Prod.fst_neg,Prod.snd_neg]; ring
@[simp] lemma neg_cr (u v : Pt) : cr (-u) v = -cr u v := by
  simp only [cr,Prod.fst_neg,Prod.snd_neg]; ring
lemma cr_smul (s : ℝ) (u v : Pt) : cr u (s • v) = s * cr u v := by
  simp only [cr,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
lemma smul_cr (s : ℝ) (u v : Pt) : cr (s • u) v = s * cr u v := by
  simp only [cr,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

lemma ip_sub (u v w : Pt) : ip u (v-w) = ip u v - ip u w := by
  simp only [ip,Prod.fst_sub,Prod.snd_sub]; ring
lemma ip_smul (s : ℝ) (u v : Pt) : ip u (s • v) = s * ip u v := by
  simp only [ip,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
lemma ip_pos (hv : v ≠ 0) : 0 < ip v v := by
  unfold ip
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun hh => hv (Prod.ext h hh)
    nlinarith [sq_pos_of_ne_zero h']
  nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]

lemma cr_expand (v w u z : Pt) :
    cr v w * cr u z = cr v u * cr w z + cr u w * cr v z := by
  unfold cr; ring

lemma ip_expand (v u z : Pt) :
    ip v v * cr u z = ip v u * cr v z - cr v u * ip v z := by
  unfold cr ip; ring

lemma parallel (hd : d ≠ 0) (h : cr d v = 0) : ∃ t : ℝ, v = t • d := by
  unfold cr at h
  by_cases h₁ : d.1 = 0
  · have h₂ : d.2 ≠ 0 := fun hh => hd (Prod.ext h₁ hh)
    have hv : v.1 = 0 := by
      rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₂
    exact ⟨v.2 / d.2,Prod.ext (by simp [hv,h₁]) (by simp [div_mul_cancel₀ _ h₂])⟩
  refine ⟨v.1 / d.1,Prod.ext (by simp [div_mul_cancel₀ _ h₁]) ?_⟩
  simp only [Prod.smul_snd, smul_eq_mul]
  field_simp
  linarith

lemma along_iff (hd : d ≠ 0) (h : cr d x = cr d y) :
    ip d x < ip d y ↔ ∃ t : ℝ, 0 < t ∧ y-x = t • d := by
  obtain ⟨t,ht⟩ := parallel hd (v:=y-x) (by rw [cr_sub,h,sub_self])
  have hn := ip_pos hd
  rw [← sub_pos, ← ip_sub, ht, ip_smul]
  constructor
  · exact fun hh => ⟨t,pos_of_mul_pos_left hh hn.le,rfl⟩
  rintro ⟨s,hs,he⟩
  have := smul_left_injective ℝ hd he
  exact mul_pos (this.symm ▸ hs) hn

lemma along_inj (hd : d ≠ 0) (h : cr d x = cr d y) (he : ip d x = ip d y) : x = y := by
  obtain ⟨t,ht⟩ := parallel hd (v:=x-y) (by rw [cr_sub,h,sub_self])
  have hh : ip d (x-y) = 0 := by rw [ip_sub,he,sub_self]
  rw [ht,ip_smul] at hh
  rw [(mul_eq_zero.mp hh).resolve_right (ip_pos hd).ne',zero_smul] at ht
  exact sub_eq_zero.mp ht

def ray (v : Pt) := ‖v‖⁻¹ • v

lemma ray_unit (hv : v ≠ 0) : ‖ray v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  rw [ray,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']

lemma unit_ne (hv : ‖v‖ = 1) : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; exact one_pos)

lemma ray_of_smul (hd : ‖d‖ = 1) (ht : 0 < t) : ray (t • d) = d := by
  rw [ray,norm_smul,hd,Real.norm_of_nonneg ht.le,mul_one,smul_smul,
    inv_mul_cancel₀ ht.ne',one_smul]

lemma smul_ray (hv : v ≠ 0) : v = ‖v‖ • ray v := by
  rw [ray,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]

lemma unit_eq (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (ht : 0 < t) (h : e = t • d) : e = d := by
  calc
    e = ray (1 • e) := (ray_of_smul he one_pos).symm
    _ = d := by rw [one_smul,h,ray_of_smul hd ht]

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def cnt {α : Type} (A : Finset α) := (A.card : ℝ)

variable {α β : Type} {A B C : Finset α} {D : Finset β}

lemma cnt_nn (A : Finset α) : 0 ≤ cnt A := Nat.cast_nonneg _
lemma cnt_one (h : A.Nonempty) : 1 ≤ cnt A := by
  unfold cnt
  exact_mod_cast card_pos.mpr h

lemma cnt_le (h : A ⊆ B) : cnt A ≤ cnt B := by
  unfold cnt
  exact_mod_cast card_le_card h

lemma cnt_single (h : ∀ {x y}, x ∈ A → y ∈ A → x = y) : cnt A ≤ 1 := by
  unfold cnt
  exact_mod_cast card_le_one_iff.mpr h

lemma cnt_pair [DecidableEq α] (a b : α) : cnt ({a,b} : Finset α) ≤ 2 := by
  unfold cnt
  exact_mod_cast (card_le_two (a:=a) (b:=b))

lemma cnt_eq_one (h : A.Nonempty) (hu : ∀ {x y}, x ∈ A → y ∈ A → x = y) :
    cnt A = 1 := le_antisymm (cnt_single hu) (cnt_one h)

@[simp] lemma cnt_empty : cnt (∅ : Finset α) = 0 := by simp [cnt]
@[simp] lemma cnt_insert_one (a : α) : cnt ({a} : Finset α) = 1 := by simp [cnt]

lemma cnt_sum (A : Finset α) : ∑ _ ∈ A, (1 : ℝ) = cnt A := by simp [cnt]

lemma cnt_filter (p : α → Prop) [DecidablePred p] (A : Finset α) :
    cnt (A.filter p) = ∑ x ∈ A, if p x then 1 else 0 := (sum_boole p A).symm

lemma cnt_split (p : α → Prop) [DecidablePred p] (A : Finset α) :
    cnt (A.filter p) + cnt (A.filter fun x => ¬p x) = cnt A := by
  unfold cnt
  rw [← Nat.cast_add,card_filter_add_card_filter_not]

lemma cnt_disj [DecidableEq α] (h : Disjoint A B) : cnt (A ∪ B) = cnt A + cnt B := by
  simp only [cnt,card_union_of_disjoint h,Nat.cast_add]

lemma cnt_union_le [DecidableEq α] (hA : A ⊆ C) (hB : B ⊆ C) (h : Disjoint A B) :
    cnt A + cnt B ≤ cnt C := by
  rw [← cnt_disj h]
  exact cnt_le (union_subset hA hB)

lemma cnt_inj (f : α → β) (hf : ∀ x ∈ A, f x ∈ D)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) : cnt A ≤ cnt D := by
  unfold cnt
  exact_mod_cast card_le_card_of_injOn (s:=A) (t:=D) f (fun _ => hf _) (fun _ h _ => hi _ h _)

lemma cnt_swap (A : Finset α) (D : Finset β) (p : α → β → Prop)
    [∀ x y, Decidable (p x y)] :
    ∑ x ∈ A, cnt (D.filter fun y => p x y) = ∑ y ∈ D, cnt (A.filter fun x => p x y) := by
  simp_rw [cnt_filter]
  exact sum_comm

lemma cnt_add {S T : Finset Pt} (hs : S.Nonempty) (ht : T.Nonempty) :
    cnt S + cnt T - 1 ≤ cnt (S+T) := by
  have h := cauchy_davenport_of_isAddTorsionFree hs ht
  have ha : #S + #T ≤ #(S+T) + 1 := by omega
  rw [sub_le_iff_le_add]
  unfold cnt
  exact_mod_cast ha

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def Flat (A : Finset Pt) := ∃ d : Pt, d ≠ 0 ∧ ∀ x ∈ A, ∀ y ∈ A, cr d x = cr d y
def Full (A : Finset Pt) := ¬Flat A

/-- A direction oriented so that the set is on the left of the line through x. -/
def Supports (A : Finset Pt) (x d : Pt) := ∀ p ∈ A, cr d x ≤ cr d p

/-- Points admitting a supporting line, including those strictly
between two other points on a face. -/
def Exposed (A : Finset Pt) (x : Pt) := ∃ d : Pt, d ≠ 0 ∧ Supports A x d
def face (A : Finset Pt) (d : Pt) := A.filter fun x => Supports A x d
def skin (A : Finset Pt) := A.filter (Exposed A)
def core (A : Finset Pt) := A.filter fun x => ¬ Exposed A x

variable {A B : Finset Pt} {x y d e v z : Pt} {t : ℝ}

lemma Full.two (h : Full A) : 1 < #A := by
  by_contra! h1
  refine h ⟨(1,0),by simp,fun x hx y hy => ?_⟩
  rw [card_le_one_iff.mp h1 hx hy]

lemma Full.ne (h : Full A) : A.Nonempty := card_pos.mp (lt_trans one_pos h.two)

lemma Full.three (h : Full A) : 3 ≤ cnt A := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h.two
  have hn : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨z,hz,he⟩ : ∃ z ∈ A, cr (y-x) x ≠ cr (y-x) z := by
    by_contra! hh
    exact h ⟨y-x,hn,fun u hu v hv => (hh u hu).symm.trans (hh v hv)⟩
  have hxz : x ≠ z := fun hh => he (by rw [hh])
  have hyz : y ≠ z := by
    rintro rfl
    exact he (sub_eq_zero.mp (by rw [← cr_sub,← neg_sub,neg_cr,cr_self,neg_zero]))
  have hsub : ({x,y,z} : Finset Pt) ⊆ A := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have hs : cnt ({x,y,z} : Finset Pt) = 3 := by simp [cnt,hxy,hxz,hyz]
  exact hs ▸ cnt_le hsub

lemma Full.add (h : Full A) (hb : B.Nonempty) : Full (A+B) := by
  obtain ⟨b,hb⟩ := hb
  rintro ⟨d,hd,he⟩
  refine h ⟨d,hd,fun x hx y hy => ?_⟩
  have hs := he (x+b) (add_mem_add hx hb) (y+b) (add_mem_add hy hb)
  simpa only [cr_add,add_left_inj] using hs

lemma Supports.diff (hs : Supports A x d) (hy : y ∈ A) : 0 ≤ cr d (y-x) := by
  rw [cr_sub]; exact sub_nonneg.mpr (hs y hy)

lemma supports_of_diff (h : ∀ y ∈ A, 0 ≤ cr d (y-x)) : Supports A x d := by
  intro y hy
  exact sub_nonneg.mp (by rw [← cr_sub]; exact h y hy)

lemma Supports.smul (hs : Supports A x d) (ht : 0 ≤ t) : Supports A x (t • d) := by
  intro y hy
  rw [smul_cr,smul_cr]
  exact mul_le_mul_of_nonneg_left (hs y hy) ht

lemma Supports.unscale (hs : Supports A x (t • d)) (ht : 0 < t) : Supports A x d := by
  intro y hy
  exact le_of_mul_le_mul_left (by rw [← smul_cr,← smul_cr]; exact hs y hy) ht

lemma Supports.strict (hs : Supports A x d) (h : Full A) (hd : d ≠ 0) :
    ∃ p ∈ A, 0 < cr d (p-x) := by
  by_contra! hh
  have ha (y) (hy : y ∈ A) : cr d y = cr d x :=
    sub_eq_zero.mp (by rw [← cr_sub]; exact le_antisymm (hh y hy) (hs.diff hy))
  exact h ⟨d,hd,fun u hu v hv => (ha u hu).trans (ha v hv).symm⟩

lemma Supports.parallel_pos (hs : Supports A x d) (he : Supports A x e)
    (h : Full A) (hd : d ≠ 0) (he' : e ≠ 0) (hc : cr d e = 0) :
    ∃ t : ℝ, 0 < t ∧ e = t • d := by
  obtain ⟨t,rfl⟩ := parallel hd hc
  obtain ⟨p,hp,hp'⟩ := he.strict h he'
  rw [smul_cr] at hp'
  exact ⟨t,pos_of_mul_pos_left hp' (hs.diff hp),rfl⟩

lemma Supports.parallel_eq (hs : Supports A x d) (he : Supports A x e)
    (h : Full A) (hd : ‖d‖ = 1) (he' : ‖e‖ = 1) (hc : cr d e = 0) : e = d := by
  obtain ⟨_,ht,he⟩ := hs.parallel_pos he h (unit_ne hd) (unit_ne he') hc
  exact unit_eq hd he' ht he

lemma Supports.between (hs : Supports A x d) (he : Supports A x e)
    (hde : 0 < cr d e) (hd : 0 ≤ cr d v) (hv : 0 ≤ cr v e) : Supports A x v := by
  apply supports_of_diff
  intro p hp
  apply nonneg_of_mul_nonneg_right _ hde
  rw [cr_expand]
  exact add_nonneg (mul_nonneg hd (he.diff hp)) (mul_nonneg hv (hs.diff hp))

lemma Supports.add (hs : Supports A x d) (ht : Supports B y d) :
    Supports (A+B) (x+y) d := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  rw [cr_add,cr_add]
  exact add_le_add (hs a ha) (ht b hb)

lemma Supports.left (hs : Supports (A+B) (x+y) d) (hy : y ∈ B) : Supports A x d := by
  intro p hp
  simpa only [cr_add,add_le_add_iff_right] using hs (p+y) (add_mem_add hp hy)

lemma Supports.right (hs : Supports (A+B) (x+y) d) (hx : x ∈ A) : Supports B y d := by
  intro p hp
  simpa only [cr_add,add_le_add_iff_left] using hs (x+p) (add_mem_add hx hp)

lemma mem_face : x ∈ face A d ↔ x ∈ A ∧ Supports A x d := mem_filter
lemma mem_skin : x ∈ skin A ↔ x ∈ A ∧ Exposed A x := mem_filter
lemma mem_core : x ∈ core A ↔ x ∈ A ∧ ¬ Exposed A x := mem_filter

lemma face_sub (A : Finset Pt) (d : Pt) : face A d ⊆ A := filter_subset _ _
lemma skin_sub (A : Finset Pt) : skin A ⊆ A := filter_subset _ _
lemma core_sub (A : Finset Pt) : core A ⊆ A := filter_subset _ _

lemma face_ne (hA : A.Nonempty) (d : Pt) : (face A d).Nonempty := by
  obtain ⟨x,hx,he⟩ := A.exists_min_image (cr d) hA
  exact ⟨x,mem_face.mpr ⟨hx,he⟩⟩

lemma face_same (hx : x ∈ face A d) (hy : y ∈ face A d) : cr d x = cr d y :=
  le_antisymm ((mem_face.mp hx).2 _ (face_sub _ _ hy)) ((mem_face.mp hy).2 _ (face_sub _ _ hx))

lemma Supports.face_of_eq (hs : Supports A x d) (hy : y ∈ A) (he : cr d y = cr d x) :
    y ∈ face A d := mem_face.mpr ⟨hy,fun p hp => he ▸ hs p hp⟩

lemma face_add (A B : Finset Pt) (d : Pt) : face A d + face B d ⊆ face (A+B) d := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  exact mem_face.mpr ⟨add_mem_add (face_sub _ _ ha) (face_sub _ _ hb),
    (mem_face.mp ha).2.add (mem_face.mp hb).2⟩

lemma cnt_skin_core (A : Finset Pt) : cnt (skin A) + cnt (core A) = cnt A :=
  cnt_split _ _

lemma core_add (A B : Finset Pt) : core A + B ⊆ core (A+B) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  refine mem_core.mpr ⟨add_mem_add (core_sub A ha) hb,?_⟩
  rintro ⟨d,hd,h⟩
  exact (mem_core.mp ha).2 ⟨d,hd,h.left hb⟩

lemma add_core (A B : Finset Pt) : A + core B ⊆ core (A+B) := by
  rw [add_comm,add_comm A]; exact core_add B A

lemma core_smaller (ha : A.Nonempty) : #(core A) < #A := by
  obtain ⟨x,hx⟩ := face_ne ha (1,0)
  refine card_lt_card ⟨core_sub _,fun h => ?_⟩
  exact (mem_core.mp (h (face_sub _ _ hx))).2 ⟨(1,0),by simp,(mem_face.mp hx).2⟩

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def Forward (A : Finset Pt) (x d : Pt) := ∃ y ∈ A, ∃ t : ℝ, 0 < t ∧ y-x = t • d
def Launch (A : Finset Pt) (x d : Pt) := Supports A x d ∧ Forward A x d

def dirs (A : Finset Pt) := ((A ×ˢ A).image fun p => ray (p.2 - p.1)).erase 0

variable {A : Finset Pt} {x y d e u v : Pt}

lemma Forward.side (hy : Forward A x d) (hs : Supports A x v) : 0 ≤ cr v d := by
  obtain ⟨y,hy,t,ht,he⟩ := hy
  have h := hs.diff hy
  rw [he,cr_smul] at h
  exact nonneg_of_mul_nonneg_right h ht

lemma Launch.unique (hs : Launch A x d) (he : Launch A x e) (h : Full A)
    (hd : ‖d‖ = 1) (hu : ‖e‖ = 1) : e = d := by
  refine hs.1.parallel_eq he.1 h hd hu (le_antisymm ?_ (he.2.side hs.1))
  rw [cr_flip]; exact neg_nonpos.mpr (hs.2.side he.1)

lemma dirs_unit (hd : d ∈ dirs A) : ‖d‖ = 1 := by
  obtain ⟨hn,he⟩ := mem_erase.mp hd
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  exact ray_unit (fun hp => hn (by simp [hp,ray]))

lemma Forward.mem_dirs (hy : Forward A x d) (hx : x ∈ A) (hd : ‖d‖ = 1) :
    d ∈ dirs A := by
  obtain ⟨y,hy,t,ht,he⟩ := hy
  refine mem_erase.mpr ⟨unit_ne hd,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩⟩
  change ray (y-x) = d
  rw [he,ray_of_smul hd ht]

lemma Forward.of_diff (hy : y ∈ A) (hn : y-x ≠ 0) : Forward A x (ray (y-x)) :=
  ⟨y,hy,_,norm_pos_iff.mpr hn,smul_ray hn⟩

lemma Launch.normalize (hs : Launch A x d) (hd : d ≠ 0) : Launch A x (ray d) := by
  obtain ⟨y,hy,t,ht,he⟩ := hs.2
  refine ⟨hs.1.smul (inv_nonneg.mpr (norm_nonneg _)),y,hy,t*‖d‖,
    mul_pos ht (norm_pos_iff.mpr hd),?_⟩
  rw [mul_smul,← smul_ray hd,he]

/-- Rotate a supporting line to the first forward point, by taking
the largest cotangent among the strictly leftward points. -/
lemma launch_of_exposed (ha : Full A) (hx : x ∈ skin A) :
    ∃ d ∈ dirs A, Launch A x d := by
  obtain ⟨hm,v,hv,hs⟩ := mem_skin.mp hx
  by_cases hf : Forward A x v
  · have hu := Launch.normalize (d:=v) ⟨hs,hf⟩ hv
    exact ⟨_,hu.2.mem_dirs hm (ray_unit hv),hu⟩
  let F := A.filter fun y => 0 < cr v (y-x)
  obtain ⟨q,hq,hq'⟩ := hs.strict ha hv
  obtain ⟨y,hy,hy'⟩ := F.exists_max_image (fun y => ip v (y-x) / cr v (y-x))
    ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩
  obtain ⟨hym,hyp⟩ := mem_filter.mp hy
  have hn : y-x ≠ 0 := by intro he; rw [he,cr_zero] at hyp; exact lt_irrefl _ hyp
  have h : Supports A x (y-x) := by
    apply supports_of_diff
    intro p hp
    rcases (hs.diff hp).eq_or_lt with he|hlt
    · obtain ⟨t,ht⟩ := parallel hv he.symm
      have ht' : t ≤ 0 := le_of_not_gt fun hh => hf ⟨p,hp,t,hh,ht⟩
      rw [ht,cr_smul,cr_flip]
      exact mul_nonneg_of_nonpos_of_nonpos ht' (neg_nonpos.mpr hyp.le)
    · have hh := (div_le_div_iff₀ hlt hyp).mp (hy' p (mem_filter.mpr ⟨hp,hlt⟩))
      apply nonneg_of_mul_nonneg_right _ (ip_pos hv)
      rw [ip_expand]
      exact sub_nonneg.mpr (by rw [mul_comm (cr v (y-x))]; exact hh)
  have hu : Launch A x (ray (y-x)) :=
    ⟨h.smul (inv_nonneg.mpr (norm_nonneg _)),Forward.of_diff hym hn⟩
  exact ⟨_,hu.2.mem_dirs hm (ray_unit hn),hu⟩

lemma launch_iff (hx : x ∈ A) (hd : d ≠ 0) :
    Launch A x d ↔ x ∈ face A d ∧ ∃ y ∈ face A d, ip d x < ip d y := by
  constructor
  · rintro ⟨hs,y,hy,t,ht,he⟩
    have h : cr d y = cr d x := sub_eq_zero.mp (by rw [← cr_sub,he,cr_smul,cr_self,mul_zero])
    exact ⟨mem_face.mpr ⟨hx,hs⟩,y,hs.face_of_eq hy h,(along_iff hd h.symm).mpr ⟨t,ht,he⟩⟩
  rintro ⟨hx,y,hy,hlt⟩
  exact ⟨(mem_face.mp hx).2,y,face_sub _ _ hy,(along_iff hd (face_same hx hy)).mp hlt⟩

lemma launch_count (ha : A.Nonempty) (hd : d ≠ 0) :
    cnt (A.filter fun x => Launch A x d) = cnt (face A d) - 1 := by
  obtain ⟨y,hy,he⟩ := (face A d).exists_max_image (ip d) (face_ne ha d)
  have hh : (A.filter fun x => Launch A x d) = (face A d).erase y := by
    ext x
    rw [mem_filter,mem_erase]
    constructor
    · rintro ⟨hx,hl⟩
      obtain ⟨hf,z,hz,ht⟩ := (launch_iff hx hd).mp hl
      exact ⟨fun h => (lt_irrefl _ (h ▸ ht.trans_le (he z hz))),hf⟩
    rintro ⟨hne,hx⟩
    refine ⟨face_sub _ _ hx,(launch_iff (face_sub _ _ hx) hd).mpr ⟨hx,y,hy,?_⟩⟩
    exact lt_of_le_of_ne (he x hx) (fun heq => hne (along_inj hd (face_same hx hy) heq))
  rw [hh,eq_sub_iff_add_eq,cnt,cnt,← Nat.cast_one (R:=ℝ),← Nat.cast_add,
    card_erase_add_one hy]

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

/-- Give a collinear set both sides of its segment, with one contribution
for each gap between consecutive points on each side. -/
def rim (A : Finset Pt) : ℝ := if Flat A then 2*(cnt A - 1) else cnt (skin A)
def weight (A : Finset Pt) := 2*cnt A - 2 - rim A
def mix (A B : Finset Pt) := (weight (A+B) - weight A - weight B)/2

variable {A B D : Finset Pt} {x d : Pt}

lemma Flat.rim_eq (ha : Flat A) : rim A = 2*(cnt A - 1) := if_pos ha
lemma Full.rim_eq (ha : Full A) : rim A = cnt (skin A) := if_neg ha

lemma Flat.weight_eq (ha : Flat A) : weight A = 0 := by
  rw [weight,ha.rim_eq]
  ring

lemma Full.weight_eq (ha : Full A) : weight A = cnt A + cnt (core A) - 2 := by
  rw [weight,ha.rim_eq]
  linarith [cnt_skin_core A]

lemma weight_nn (A : Finset Pt) : 0 ≤ weight A := by
  by_cases h : Flat A
  · rw [h.weight_eq]
  have ha : Full A := h
  rw [ha.weight_eq]
  linarith [ha.three,cnt_nn (core A)]

lemma mix_comm (A B : Finset Pt) : mix A B = mix B A := by
  unfold mix; rw [add_comm A]; ring

lemma Full.peel (ha : Full A) :
    weight A = weight (core A) + rim A + rim (core A) := by
  unfold weight
  rw [ha.rim_eq]
  linarith [cnt_skin_core A]

lemma rim_decomp (ha : Full A) (hd : ∀ d ∈ D, ‖d‖ = 1) :
    ∑ d ∈ D, (cnt (face A d)-1) =
      ∑ x ∈ skin A, cnt (D.filter fun d => Launch A x d) := by
  rw [← cnt_swap D (skin A) (fun d x => Launch A x d)]
  refine sum_congr rfl fun d h => ?_
  have hsub : ((skin A).filter fun x => Launch A x d) = A.filter fun x => Launch A x d := by
    ext x
    rw [mem_filter,mem_skin,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun hh => ⟨⟨hh.1,d,unit_ne (hd _ h),hh.2.1⟩,hh.2⟩⟩
  rw [hsub,launch_count ha.ne (unit_ne (hd _ h))]

lemma rim_upper (ha : Full A) (hd : ∀ d ∈ D, ‖d‖ = 1) :
    ∑ d ∈ D, (cnt (face A d)-1) ≤ rim A := by
  rw [rim_decomp ha hd,ha.rim_eq,← cnt_sum]
  refine sum_le_sum fun x _ => cnt_single ?_
  intro d e h₁ h₂
  obtain ⟨h₁,h₃⟩ := mem_filter.mp h₁
  obtain ⟨h₂,h₄⟩ := mem_filter.mp h₂
  exact h₄.unique h₃ ha (hd _ h₂) (hd _ h₁)

lemma Full.rim_dirs (ha : Full A) : rim A ≤ ∑ d ∈ dirs A, (cnt (face A d)-1) := by
  rw [rim_decomp ha (fun _ h => dirs_unit h),ha.rim_eq,← cnt_sum]
  refine sum_le_sum fun x hx => cnt_one ?_
  obtain ⟨d,hd,hl⟩ := launch_of_exposed ha hx
  exact ⟨d,mem_filter.mpr ⟨hd,hl⟩⟩

lemma rim_cover (A : Finset Pt) :
    ∃ D : Finset Pt, (∀ d ∈ D, ‖d‖ = 1) ∧ rim A ≤ ∑ d ∈ D, (cnt (face A d)-1) := by
  by_cases ha : Flat A
  · rw [ha.rim_eq]
    obtain ⟨v,hv,h⟩ := ha
    let d := ray v
    have hd : ‖d‖ = 1 := ray_unit hv
    have hne : d ≠ -d := by
      intro hh
      have h2 : (2:ℝ) • d = 0 := by rw [two_smul,← sub_neg_eq_add,← hh,sub_self]
      exact unit_ne hd ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hd' (x) (hx : x ∈ A) (y) (hy : y ∈ A) : cr d x = cr d y := by
      simp only [d,ray,smul_cr,h x hx y hy]
    have hf : face A d = A := filter_true_of_mem (fun x hx y hy => (hd' x hx y hy).le)
    have hg : face A (-d) = A := filter_true_of_mem (fun x hx y hy => by
      rw [neg_cr,neg_cr,hd' x hx y hy])
    refine ⟨{d,-d},?_,?_⟩
    · intro u hu; simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> simp [hd]
    rw [sum_pair hne,hf,hg,two_mul]
  · exact ⟨dirs A,fun _ h => dirs_unit h,Full.rim_dirs ha⟩

lemma rim_lower (ha : A.Nonempty) (hs : D ⊆ B) :
    ∑ d ∈ D, (cnt (face A d)-1) ≤ ∑ d ∈ B, (cnt (face A d)-1) :=
  sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => sub_nonneg.mpr (cnt_one (face_ne ha d)))

/-- Each exposed face grows by at least the number of gaps on the other
face in the same direction. Sum over a common finite set of directions. -/
lemma rim_add (ha : Full A) (hb : B.Nonempty) : rim A + rim B ≤ rim (A+B) := by
  obtain ⟨D,hd,ha'⟩ := rim_cover A
  obtain ⟨E,he,hb'⟩ := rim_cover B
  have hde (d) (h : d ∈ D ∪ E) : ‖d‖ = 1 := (mem_union.mp h).elim (hd d) (he d)
  apply le_trans _ (rim_upper (ha.add hb) hde)
  have h₁ := ha'.trans (rim_lower ha.ne (subset_union_left (s₂:=E)))
  have h₂ := hb'.trans (rim_lower hb (subset_union_right (s₁:=D)))
  apply le_trans (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have h := (cnt_add (face_ne ha.ne d) (face_ne hb d)).trans (cnt_le (face_add A B d))
  linarith

lemma peel_credit (ha : Full A) (hb : Full B) (hi : (core A).Nonempty) :
    rim B + mix (core A) B ≤ mix A B := by
  have hh := rim_add hb hi
  rw [add_comm B] at hh
  have h : cnt (core A+B) + rim (A+B) ≤ cnt (A+B) := by
    rw [(ha.add hb.ne).rim_eq]
    linarith [cnt_le (core_add A B),cnt_skin_core (A+B)]
  unfold mix
  rw [ha.peel]
  unfold weight
  linarith [rim_add ha hb.ne]

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

/-- Neither d nor its reverse supports the set at x. -/
def Between (A : Finset Pt) (x d : Pt) := ¬Supports A x d ∧ ¬Supports A x (-d)

/-- Every support at x is strictly to one side of d. -/
def OneSide (A : Finset Pt) (x d : Pt) :=
  ∀ v : Pt, v ≠ 0 → Supports A x v → 0 < cr v d

variable {A B : Finset Pt} {x y d e v w : Pt} {t : ℝ}

lemma Between.nonzero (hb : Between A x d) (hd : d ≠ 0) (hs : Supports A x v) (hv : v ≠ 0) :
    cr v d ≠ 0 := by
  intro hh
  obtain ⟨s,hs',he⟩ : ∃ s : ℝ, s ≠ 0 ∧ d = s • v := by
    obtain ⟨s,he⟩ := parallel hv hh
    exact ⟨s,fun hz => hd (by rw [he,hz,zero_smul]),he⟩
  rcases hs'.lt_or_gt with h|h
  · exact hb.2 (by rw [he,← neg_smul]; exact hs.smul (neg_nonneg.mpr h.le))
  exact hb.1 (by rw [he]; exact hs.smul h.le)

lemma Between.conflict (hb : Between A x d) (ha : Full A) (hd : d ≠ 0)
    (hs : Supports A x v) (ht : Supports A x w) (h₁ : 0 < cr v d) (h₂ : cr w d < 0) :
    False := by
  let u := cr v d • w + (-cr w d) • v
  have hk (y) : cr u y = cr v d * cr w y + (-cr w d) * cr v y := by
    simp only [u,add_cr,smul_cr]
  have hu : Supports A x u := by
    intro p hp
    rw [hk,hk]
    exact add_le_add (mul_le_mul_of_nonneg_left (ht p hp) h₁.le)
      (mul_le_mul_of_nonneg_left (hs p hp) (neg_nonneg.mpr h₂.le))
  have hn : u ≠ 0 := by
    obtain ⟨p,hp,hh⟩ := ht.strict ha (by intro he; rw [he,zero_cr] at h₂; exact lt_irrefl _ h₂)
    have hpos : 0 < cr u (p-x) := by
      rw [hk]
      exact add_pos_of_pos_of_nonneg (mul_pos h₁ hh)
        (mul_nonneg (neg_nonneg.mpr h₂.le) (hs.diff hp))
    intro he; rw [he,zero_cr] at hpos; exact lt_irrefl _ hpos
  exact hb.nonzero hd hu hn (by rw [hk]; ring)

lemma Between.side (hb : Between A x d) (ha : Full A) (hd : d ≠ 0) :
    OneSide A x d ∨ OneSide A x (-d) := by
  by_cases hh : OneSide A x d
  · exact Or.inl hh
  unfold OneSide at hh
  push Not at hh
  obtain ⟨w,hw,hs,hlt⟩ := hh
  right
  intro v hv ht
  rw [cr_neg,neg_pos]
  exact lt_of_le_of_ne (le_of_not_gt fun hp =>
    hb.conflict ha hd ht hs hp (lt_of_le_of_ne hlt (hb.nonzero hd hs hw))) (hb.nonzero hd ht hv)

lemma Supports.same_side (hs : Supports A x v) (ht : Supports A y w) (hx : x ∈ A)
    (hy : y ∈ A) (hd : d ≠ 0) (he : cr d x = cr d y) (h₁ : 0 < cr v d)
    (h₂ : 0 < cr w d) : x = y := by
  obtain ⟨t,ht'⟩ := parallel hd (v:=y-x) (by rw [cr_sub,he,sub_self])
  have hh := hs.diff hy
  have hk := ht.diff hx
  rw [ht',cr_smul] at hh
  rw [← neg_sub,ht',cr_neg,cr_smul,neg_nonneg] at hk
  have heq := le_antisymm (nonpos_of_mul_nonpos_left hk h₂) (nonneg_of_mul_nonneg_left hh h₁)
  rw [heq,zero_smul] at ht'
  exact (sub_eq_zero.mp ht').symm

lemma Supports.same_side_neg (hs : Supports A x v) (ht : Supports A y w) (hx : x ∈ A)
    (hy : y ∈ A) (hd : d ≠ 0) (he : cr d x = cr d y) (h₁ : cr v d < 0)
    (h₂ : cr w d < 0) : x = y :=
  hs.same_side ht hx hy (neg_ne_zero.mpr hd) (by rw [neg_cr,neg_cr,he])
    (by rwa [cr_neg,neg_pos]) (by rwa [cr_neg,neg_pos])

lemma cnt_two_sides {S : Finset Pt} (hs : S ⊆ A) (hd : d ≠ 0)
    (he : ∀ x ∈ S, ∀ y ∈ S, cr d x = cr d y)
    (hb : ∀ x ∈ S, Between A x d) (hu : ∀ x ∈ S, Exposed A x) : cnt S ≤ 2 := by
  let p (x : Pt) := ∃ v, Supports A x v ∧ 0 < cr v d
  have h₁ : cnt (S.filter p) ≤ 1 := by
    apply cnt_single
    intro x y hx hy
    obtain ⟨hx,v,hv,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,w,hw,h₂⟩ := mem_filter.mp hy
    exact hv.same_side hw (hs hx) (hs hy) hd (he x hx y hy) h₁ h₂
  have h₂ : cnt (S.filter fun x => ¬p x) ≤ 1 := by
    apply cnt_single
    intro x y hx hy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    obtain ⟨v,hv,hv'⟩ := hu x hx
    obtain ⟨w,hw,hw'⟩ := hu y hy
    exact hv'.same_side_neg hw' (hs hx) (hs hy) hd (he x hx y hy)
      (lt_of_le_of_ne (le_of_not_gt fun h => h₁ ⟨v,hv',h⟩) ((hb x hx).nonzero hd hv' hv))
      (lt_of_le_of_ne (le_of_not_gt fun h => h₂ ⟨w,hw',h⟩) ((hb y hy).nonzero hd hw' hw))
  linarith [cnt_split p S]

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def levels (A : Finset Pt) (d : Pt) := A.image (cr d)
def row (A : Finset Pt) (d : Pt) (r : ℝ) := A.filter fun x => cr d x = r
def width (A : Finset Pt) (d : Pt) := cnt (levels A d)
def Thin (A : Finset Pt) := ∃ d : Pt, d ≠ 0 ∧ width A d ≤ 2

structure Span (A : Finset Pt) (d : Pt) (l r : ℝ) : Prop where
  low : l ∈ levels A d
  high : r ∈ levels A d
  distinct : l < r
  bounds : ∀ u ∈ levels A d, l ≤ u ∧ u ≤ r

variable {A B : Finset Pt} {d x y : Pt} {l r s u : ℝ}

lemma mem_levels : u ∈ levels A d ↔ ∃ x ∈ A, cr d x = u := mem_image
lemma mem_row : x ∈ row A d u ↔ x ∈ A ∧ cr d x = u := mem_filter
lemma levels_mem (d : Pt) (hx : x ∈ A) : cr d x ∈ levels A d := mem_image_of_mem _ hx
lemma row_sub (A : Finset Pt) (d : Pt) (u : ℝ) : row A d u ⊆ A := filter_subset _ _
lemma row_ne (hu : u ∈ levels A d) : (row A d u).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_levels.mp hu
  exact ⟨x,mem_row.mpr ⟨hx,he⟩⟩

lemma row_neg (A : Finset Pt) (d : Pt) (u : ℝ) : row A (-d) (-u) = row A d u := by
  ext x; simp only [mem_row,neg_cr,neg_inj]

lemma width_neg (A : Finset Pt) (d : Pt) : width A (-d) = width A d := by
  have h : levels A (-d) = (levels A d).image Neg.neg := by
    simp only [levels,image_image,Function.comp_def]
    exact image_congr (fun x _ => neg_cr d x)
  unfold width cnt
  rw [h,card_image_of_injective _ neg_injective]

lemma get_span (ha : Full A) (hd : d ≠ 0) : ∃ l r, Span A d l r := by
  obtain ⟨x,hx,h₁⟩ := A.exists_min_image (cr d) ha.ne
  obtain ⟨y,hy,h₂⟩ := A.exists_max_image (cr d) ha.ne
  have ht : cr d x < cr d y := by
    by_contra! h
    exact ha ⟨d,hd,fun a ha b hb => le_antisymm
      ((h₂ _ ha).trans (h.trans (h₁ _ hb))) ((h₂ _ hb).trans (h.trans (h₁ _ ha)))⟩
  refine ⟨_,_,levels_mem d hx,levels_mem d hy,ht,?_⟩
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_levels.mp hu
  exact ⟨h₁ a ha,h₂ a ha⟩

lemma Span.rev (h : Span A d l r) : Span A (-d) (-r) (-l) := by
  have h₀ (q) (hq : q ∈ levels A d) : -q ∈ levels A (-d) := by
    obtain ⟨x,hx,rfl⟩ := mem_levels.mp hq
    exact mem_levels.mpr ⟨x,hx,neg_cr _ _⟩
  refine ⟨h₀ _ h.high,h₀ _ h.low,neg_lt_neg h.distinct,?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_levels.mp hu
  rw [neg_cr]
  exact ⟨neg_le_neg (h.bounds _ (levels_mem _ hx)).2,neg_le_neg (h.bounds _ (levels_mem _ hx)).1⟩

lemma Span.point (h : Span A d l r) (hx : x ∈ A) : l ≤ cr d x ∧ cr d x ≤ r :=
  h.bounds _ (levels_mem d hx)

lemma between_of_points (hx : x ∈ A) (hy : y ∈ A) (h₁ : cr d x < u) (h₂ : u < cr d y)
    {z : Pt} (he : cr d z = u) : Between A z d := by
  constructor
  · exact fun h => (he.symm.trans_le (h x hx)).not_gt h₁
  · intro h
    have hh := h y hy
    rw [neg_cr,neg_cr,he] at hh
    linarith

lemma Span.between (h : Span A d l r) (h₁ : l < cr d x) (h₂ : cr d x < r) : Between A x d := by
  obtain ⟨a,ha,he⟩ := mem_levels.mp h.low
  obtain ⟨b,hb,he'⟩ := mem_levels.mp h.high
  exact between_of_points ha hb (he.trans_lt h₁) (h₂.trans_eq he'.symm) rfl

lemma Span.inside (h : Span A d l r) (hd : d ≠ 0) (hx : x ∈ core A) :
    l < cr d x ∧ cr d x < r := by
  obtain ⟨hx,hn⟩ := mem_core.mp hx
  refine ⟨lt_of_le_of_ne (h.point hx).1 ?_,lt_of_le_of_ne (h.point hx).2 ?_⟩
  · exact fun he => hn ⟨d,hd,fun y hy => he ▸ (h.point hy).1⟩
  · exact fun he => hn ⟨-d,neg_ne_zero.mpr hd,fun y hy => by
      rw [neg_cr,neg_cr,he]; exact neg_le_neg (h.point hy).2⟩

def midRows (A : Finset Pt) (d : Pt) (l r : ℝ) := ((levels A d).erase l).erase r

lemma Span.mid (h : Span A d l r) :
    u ∈ midRows A d l r ↔ u ∈ levels A d ∧ l < u ∧ u < r := by
  simp only [midRows,mem_erase]
  exact ⟨fun ⟨hr,hl,hu⟩ => ⟨hu,lt_of_le_of_ne (h.bounds _ hu).1 hl.symm,
    lt_of_le_of_ne (h.bounds _ hu).2 hr⟩,fun ⟨hu,hl,hr⟩ => ⟨hr.ne,hl.ne',hu⟩⟩

lemma Span.split (h : Span A d l r) (f : ℝ → ℝ) :
    ∑ u ∈ levels A d, f u =
      f l + f r + ∑ u ∈ midRows A d l r, f u := by
  rw [← add_sum_erase _ f h.low,← add_sum_erase _ f (mem_erase.mpr ⟨h.distinct.ne',h.high⟩),
    ← add_assoc]
  rfl

lemma Span.count (h : Span A d l r) : cnt (midRows A d l r) = width A d - 2 := by
  have hh := h.split fun _ => 1
  simp only [cnt_sum] at hh
  unfold width
  linarith

lemma Span.width_min (h : Span A d l r) : 2 ≤ width A d := by
  linarith [cnt_nn (midRows A d l r),h.count]

lemma Span.less (h : Span A d l r) (hd : d ≠ 0) : width (core A) d ≤ width A d - 2 := by
  rw [← h.count]
  refine cnt_le ?_
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_levels.mp hu
  exact h.mid.mpr ⟨levels_mem d (core_sub _ hx),h.inside hd hx⟩

lemma Span.thin (h : Span A d l r) (hh : width A d ≤ 2) :
    cnt A = cnt (row A d l) + cnt (row A d r) := by
  have h₀ : midRows A d l r = ∅ := by
    apply card_eq_zero.mp
    have : cnt (midRows A d l r) ≤ 0 := by linarith [h.count]
    simpa only [cnt,Nat.cast_nonpos] using this
  have he : row A d l ∪ row A d r = A := by
    apply Subset.antisymm (union_subset (row_sub _ _ _) (row_sub _ _ _))
    intro x hx
    by_cases hh : cr d x = l
    · exact mem_union_left _ (mem_row.mpr ⟨hx,hh⟩)
    by_cases hk : cr d x = r
    · exact mem_union_right _ (mem_row.mpr ⟨hx,hk⟩)
    have ht : cr d x ∈ midRows A d l r := mem_erase.mpr
      ⟨hk,mem_erase.mpr ⟨hh,levels_mem _ hx⟩⟩
    rw [h₀] at ht
    exact False.elim (notMem_empty _ ht)
  refine (congrArg cnt he.symm).trans (cnt_disj (disjoint_left.mpr ?_))
  intro x hx hy
  exact h.distinct.ne ((mem_row.mp hx).2.symm.trans (mem_row.mp hy).2)

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def tally (A : Finset Pt) (d : Pt) (r : ℝ) := cnt (row A d r) + cnt (row (core A) d r)

variable {A B X : Finset Pt} {d x y : Pt} {l r u a : ℝ}

lemma sum_rows (hs : A ⊆ B) (d : Pt) : ∑ u ∈ levels B d, cnt (row A d u) = cnt A := by
  have h := sum_fiberwise_of_maps_to (g:=cr d) (s:=A) (t:=levels B d)
    (fun _ h => levels_mem d (hs h)) (fun _ => (1 : ℝ))
  simpa only [cnt_sum,row] using h

lemma sum_tally (ha : Full A) (d : Pt) :
    ∑ u ∈ levels A d, tally A d u = weight A + 2 := by
  unfold tally
  rw [sum_add_distrib,sum_rows (Subset.rfl),sum_rows (core_sub A),ha.weight_eq]
  ring

lemma tally_nn (A : Finset Pt) (d : Pt) (u : ℝ) : 0 ≤ tally A d u :=
  add_nonneg (cnt_nn _) (cnt_nn _)

lemma row_partition (A : Finset Pt) (d : Pt) (u : ℝ) :
    cnt (row (skin A) d u) + cnt (row (core A) d u) = cnt (row A d u) := by
  have h (p : Pt → Prop) [DecidablePred p] :
      row (A.filter p) d u = (row A d u).filter p := by
    ext z; simp only [mem_row,mem_filter]; tauto
  unfold skin core
  rw [h,h,cnt_split]

lemma row_extreme (h : Span A d l r) (hd : d ≠ 0) (hu : u = l ∨ u = r) :
    tally A d u = cnt (row A d u) := by
  have he : row (core A) d u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp,he⟩ := mem_row.mp hp
    obtain ⟨h₁,h₂⟩ := h.inside hd hp
    rcases hu with rfl|rfl <;> linarith
  rw [tally,he,cnt_empty,add_zero]

lemma row_skin_bound (hd : d ≠ 0) (hb : ∀ x ∈ row A d u, Between A x d) :
    cnt (row (skin A) d u) ≤ 2 := by
  have hs : row (skin A) d u ⊆ row A d u := by
    intro z hz; obtain ⟨hz,he⟩ := mem_row.mp hz; exact mem_row.mpr ⟨skin_sub _ hz,he⟩
  exact cnt_two_sides (Subset.trans hs (row_sub _ _ _)) hd
    (fun _ hx _ hy => (mem_row.mp hx).2.trans (mem_row.mp hy).2.symm)
    (fun _ hx => hb _ (hs hx)) (fun _ hx => (mem_skin.mp (row_sub _ _ _ hx)).2)

lemma Span.rim_bound (h : Span A d l r) (ha : Full A) (hd : d ≠ 0) :
    rim A ≤ cnt (row A d l) + cnt (row A d r) + 2*(width A d-2) := by
  rw [ha.rim_eq,← sum_rows (skin_sub A) d,h.split]
  have he (u) : cnt (row (skin A) d u) ≤ cnt (row A d u) := by
    linarith [row_partition A d u,cnt_nn (row (core A) d u)]
  apply add_le_add (add_le_add (he l) (he r))
  have hh : ∑ u ∈ midRows A d l r, cnt (row (skin A) d u) ≤
      ∑ _ ∈ midRows A d l r, (2:ℝ) := by
    refine sum_le_sum fun u hu => row_skin_bound hd (fun x hx => ?_)
    obtain ⟨_,hl,hr⟩ := h.mid.mp hu
    rw [← (mem_row.mp hx).2] at hl hr
    exact h.between hl hr
  rw [sum_const,nsmul_eq_mul,← cnt,h.count,mul_comm] at hh
  exact hh

def Slice (X A : Finset Pt) (d : Pt) (a : ℝ) := X.Nonempty ∧ X ⊆ row A d a

lemma is_slice (ha : a ∈ levels A d) : Slice (row A d a) A d a :=
  ⟨row_ne ha,Subset.rfl⟩

lemma Slice.sub (h : Slice X A d a) : X ⊆ A := Subset.trans h.2 (row_sub _ _ _)
lemma Slice.level (h : Slice X A d a) (hx : x ∈ X) : cr d x = a := (mem_row.mp (h.2 hx)).2
lemma Slice.present (h : Slice X A d a) : a ∈ levels A d := by
  obtain ⟨x,hx⟩ := h.1
  exact mem_levels.mpr ⟨x,h.sub hx,h.level hx⟩

lemma Slice.add (h : Slice X A d a) (B : Finset Pt) (u : ℝ) :
    X + row B d u ⊆ row (A+B) d (a+u) := by
  intro z hz
  obtain ⟨x,hx,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨hb,he⟩ := mem_row.mp hb
  exact mem_row.mpr ⟨add_mem_add (h.sub hx) hb,by rw [cr_add,h.level hx,he]⟩

lemma Slice.growth (h : Slice X A d a) (hu : u ∈ levels B d) :
    cnt X + cnt (row B d u) - 1 ≤ cnt (row (A+B) d (a+u)) :=
  (cnt_add h.1 (row_ne hu)).trans (cnt_le (h.add B u))

lemma level_add (ha : a ∈ levels A d) (hu : u ∈ levels B d) : a+u ∈ levels (A+B) d := by
  obtain ⟨x,hx,rfl⟩ := mem_levels.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_levels.mp hu
  exact mem_levels.mpr ⟨x+y,add_mem_add hx hy,cr_add _ _ _⟩

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

variable {A B X : Finset Pt} {d x y b : Pt} {l r u a : ℝ}

lemma Between.sum_unique (h : Between B b d) (hb : b ∈ B) (hf : Full B) (hd : d ≠ 0)
    (hx : x ∈ A) (hy : y ∈ A) (he : cr d x = cr d y)
    (h₁ : Exposed (A+B) (x+b)) (h₂ : Exposed (A+B) (y+b)) : x = y := by
  obtain ⟨v,hv,hs⟩ := h₁
  obtain ⟨w,hw,ht⟩ := h₂
  rcases h.side hf hd with h|h
  · exact (hs.left hb).same_side (ht.left hb) hx hy hd he
      (h _ hv (hs.right hx)) (h _ hw (ht.right hy))
  exact (hs.left hb).same_side (ht.left hb) hx hy (neg_ne_zero.mpr hd)
    (by rw [neg_cr,neg_cr,he]) (h _ hv (hs.right hx)) (h _ hw (ht.right hy))

lemma Slice.core_translate (h : Slice X A d a) (hb : b ∈ B) (hf : Full B) (hd : d ≠ 0)
    (ht : Between B b d) :
    cnt X - 1 ≤ cnt (row (core (A+B)) d (a + cr d b)) := by
  let p (x : Pt) := Exposed (A+B) (x+b)
  have hl : cnt (X.filter p) ≤ 1 := by
    apply cnt_single
    intro x y hx hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,he'⟩ := mem_filter.mp hy
    exact ht.sum_unique hb hf hd (h.sub hx) (h.sub hy)
      ((h.level hx).trans (h.level hy).symm) he he'
  have hr : cnt (X.filter fun x => ¬p x) ≤ cnt (row (core (A+B)) d (a + cr d b)) := by
    refine cnt_inj (fun x => x+b) ?_ (fun _ _ _ _ => add_right_cancel)
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_row.mpr ⟨mem_core.mpr ⟨add_mem_add (h.sub hx) hb,hn⟩,by rw [cr_add,h.level hx]⟩
  linarith [cnt_split p X]

/-- At an intermediate height, the interior row gains at least the size
of the added slice minus one, even when the old interior row was empty. -/
lemma Slice.core_growth (h : Slice X A d a) (hf : Full B) (hd : d ≠ 0)
    (hu : u ∈ levels B d) (ht : ∀ b ∈ row B d u, Between B b d) :
    cnt X + cnt (row (core B) d u) - 1 ≤ cnt (row (core (A+B)) d (a+u)) := by
  by_cases he : (row (core B) d u).Nonempty
  · apply le_trans (cnt_add h.1 he)
    apply cnt_le
    intro z hz
    have hh := mem_row.mp (h.add (core B) u hz)
    exact mem_row.mpr ⟨add_core _ _ hh.1,hh.2⟩
  obtain ⟨b,hb⟩ := row_ne hu
  rw [not_nonempty_iff_eq_empty.mp he,cnt_empty,add_zero,← (mem_row.mp hb).2]
  exact h.core_translate (mem_row.mp hb).1 hf hd (ht b hb)

lemma Slice.mid_growth (h : Slice X A d a) (hf : Full B) (hd : d ≠ 0)
    (hb : Span B d l r) (hu : u ∈ midRows B d l r) :
    tally B d u + 2*(cnt X-1) ≤ tally (A+B) d (a+u) := by
  obtain ⟨hu,hl,hr⟩ := hb.mid.mp hu
  have ht (b) (hm : b ∈ row B d u) : Between B b d := by
    rw [← (mem_row.mp hm).2] at hl hr
    exact hb.between hl hr
  unfold tally
  linarith [h.growth hu,h.core_growth hf hd hu ht]

lemma Slice.sum_mid (h : Slice X A d a) (hf : Full B) (hd : d ≠ 0) (hb : Span B d l r) :
    ∑ u ∈ midRows B d l r, tally B d u + (width B d - 2) * (2*(cnt X-1)) ≤
      ∑ u ∈ midRows B d l r, tally (A+B) d (a+u) := by
  have hh := sum_le_sum fun u hu => h.mid_growth hf hd hb (u:=u) hu
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← cnt,hb.count] at hh
  exact hh

lemma Slice.edge_growth (h : Slice X A d a) (hd : d ≠ 0) (hb : Span B d l r)
    (hu : u = l ∨ u = r) :
    tally B d u + (cnt X - 1) ≤ tally (A+B) d (a+u) := by
  have hm : u ∈ levels B d := hu.elim (fun he => he ▸ hb.low) (fun he => he ▸ hb.high)
  rw [row_extreme hb hd hu,tally]
  linarith [h.growth hm,cnt_nn (row (core (A+B)) d (a+u))]

lemma shift_le {Z : Finset ℝ} (ha : a ∈ levels A d) (hz : Z ⊆ levels (A+B) d)
    (hh : ∀ u ∈ levels B d, a+u ∉ Z) :
    ∑ u ∈ Z, tally (A+B) d u + ∑ u ∈ levels B d, tally (A+B) d (a+u) ≤
      ∑ u ∈ levels (A+B) d, tally (A+B) d u := by
  let W := (levels B d).image (fun u => a+u)
  have hw : W ⊆ levels (A+B) d := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact level_add ha hu
  have hdis : Disjoint Z W := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact hh u hu hx
  have h := sum_le_sum_of_subset_of_nonneg (f:=tally (A+B) d) (union_subset hz hw)
    (fun i _ _ => tally_nn _ _ _)
  rw [sum_union hdis] at h
  unfold W at h
  rw [sum_image (fun _ _ _ _ => add_left_cancel)] at h
  exact h

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

variable {A B X : Finset Pt} {d : Pt} {l r u a p q : ℝ}

lemma Slice.sum_growth (h : Slice X A d a) (hf : Full B) (hd : d ≠ 0) (hb : Span B d l r) :
    weight B + 2 + 2*(width B d - 1)*(cnt X-1) + cnt (row (core (A+B)) d (a+l)) ≤
      ∑ u ∈ levels B d, tally (A+B) d (a+u) := by
  have hh := sum_tally hf d
  rw [hb.split] at hh ⊢
  have hl : tally B d l + (cnt X-1) + cnt (row (core (A+B)) d (a+l)) ≤
      tally (A+B) d (a+l) := by
    rw [row_extreme hb hd (Or.inl rfl),tally]
    linarith [h.growth hb.low]
  linarith [h.sum_mid hf hd hb,h.edge_growth hd hb (Or.inr rfl)]

lemma flat_credit (ha : Flat A) (hne : A.Nonempty) (hf : Full B) :
    ∃ d : Pt, d ≠ 0 ∧ (width B d - 1)*(cnt A-1) ≤ mix A B := by
  obtain ⟨d,hd,h⟩ := ha
  obtain ⟨x,hx⟩ := hne
  have hs : Slice A A d (cr d x) := ⟨⟨x,hx⟩,fun y hy => mem_row.mpr ⟨hy,h _ hy _ hx⟩⟩
  obtain ⟨l,r,hb⟩ := get_span hf hd
  have hc : Full (A+B) := by rw [add_comm]; exact hf.add hs.1
  have ht := shift_le (B:=B) (Z:=∅) hs.present (empty_subset _) (by simp)
  rw [sum_empty,sum_tally hc] at ht
  refine ⟨d,hd,?_⟩
  rw [mix,Flat.weight_eq (A:=A) ⟨d,hd,h⟩]
  linarith [hs.sum_growth hf hd hb,cnt_nn (row (core (A+B)) d (cr d x+l))]

lemma cross_growth (ha : Span A d p q) (hb : Span B d l r) (hd : d ≠ 0) :
    cnt (row A d q) + cnt (row B d l) - 3 ≤ cnt (row (core (A+B)) d (q+l)) := by
  have h₁ := level_add ha.low hb.low
  have h₂ := level_add ha.high hb.high
  obtain ⟨x,hx,he⟩ := mem_levels.mp h₁
  obtain ⟨y,hy,he'⟩ := mem_levels.mp h₂
  have hh (z) (hz : z ∈ row (A+B) d (q+l)) : Between (A+B) z d :=
    between_of_points hx hy (he.trans_lt (by linarith [ha.distinct]))
      ((show q+l < q+r by linarith [hb.distinct]).trans_eq he'.symm) (mem_row.mp hz).2
  linarith [row_skin_bound hd hh,(is_slice ha.high).growth hb.low,row_partition (A+B) d (q+l)]

lemma hollow_weight (hf : Full A) (he : core A = ∅) : weight A = cnt A - 2 := by
  rw [hf.weight_eq,he,cnt_empty,add_zero]

/-- Use the upper row of A with every row of B, and count the bottom
row of the sum in addition. The first shifted row is now intermediate. -/
lemma thin_shift (hf : Full A) (hg : Full B) (he : core A = ∅) (hd : d ≠ 0)
    (ha : Span A d p q) (hb : Span B d l r) (ht : width A d ≤ 2) :
    (width B d - 1)*(cnt (row A d q)-1) + cnt (row B d l)-1 ≤ mix A B := by
  have hm (u) (hu : u ∈ levels B d) : q+u ∉ ({p+l} : Finset ℝ) := by
    rw [mem_singleton]
    linarith [ha.distinct,(hb.bounds u hu).1]
  have hs := shift_le ha.high (singleton_subset_iff.mpr (level_add ha.low hb.low)) hm
  rw [sum_singleton,sum_tally (hf.add hg.ne)] at hs
  have hl : cnt (row A d p) + cnt (row B d l) - 1 ≤ tally (A+B) d (p+l) := by
    exact ((is_slice ha.low).growth hb.low).trans (le_add_of_nonneg_right (cnt_nn _))
  rw [mix,hollow_weight hf he,ha.thin ht]
  linarith [cross_growth ha hb hd,(is_slice ha.high).sum_growth hg hd hb]

lemma thin_credit (hf : Full A) (hg : Full B) (he : core A = ∅)
    (hd : d ≠ 0) (ht : width A d ≤ 2) :
    rim B / 2 + (cnt A - 4) * (width B d - 1) / 2 ≤ mix A B := by
  obtain ⟨p,q,ha⟩ := get_span hf hd
  obtain ⟨l,r,hb⟩ := get_span hg hd
  have hh := thin_shift hf hg he (neg_ne_zero.mpr hd) ha.rev hb.rev (by rwa [width_neg])
  rw [width_neg,row_neg,row_neg] at hh
  rw [ha.thin ht]
  linarith [thin_shift hf hg he hd ha hb ht,hb.rim_bound hg hd]

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def Along (d x y : Pt) := ∃ t : ℝ, 0 < t ∧ y-x = t • d
def Median (A : Finset Pt) (x d : Pt) := Launch A x d ∧ Forward A x (-d)
def mids (A : Finset Pt) (d : Pt) := A.filter fun x => Median A x d
/-- Directions of faces with at least one point strictly between the endpoints. -/
def edges (A : Finset Pt) := (dirs A).filter fun d => (mids A d).Nonempty
def corners (A : Finset Pt) := A.filter fun x => ¬∃ d ∈ edges A, Median A x d

def Tail (A : Finset Pt) (d x : Pt) :=
  x ∈ face A d ∧ ∀ y ∈ face A d, ip d x ≤ ip d y
def Head (A : Finset Pt) (d x : Pt) :=
  x ∈ face A d ∧ ∀ y ∈ face A d, ip d y ≤ ip d x

variable {A : Finset Pt} {d e x y v : Pt}

lemma Along.rev (h : Along d x y) : Along (-d) y x := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,by rw [← neg_sub,he,smul_neg]⟩

lemma Along.unrev (h : Along (-d) y x) : Along d x y := by simpa using h.rev

lemma Along.face_mem (h : Along d x y) (hs : Supports A x d) (hy : y ∈ A) : y ∈ face A d := by
  obtain ⟨t,_,he⟩ := h
  exact hs.face_of_eq hy (sub_eq_zero.mp (by rw [← cr_sub,he,cr_smul,cr_self,mul_zero]))

lemma Along.rev_face (h : Along d x y) (hs : Supports A y d) (hx : x ∈ A) : x ∈ face A d := by
  obtain ⟨t,_,he⟩ := h
  exact hs.face_of_eq hx (sub_eq_zero.mp (by rw [← cr_sub,← neg_sub,he,cr_neg,cr_smul,cr_self,
    mul_zero,neg_zero]))

lemma mem_mids : x ∈ mids A d ↔ x ∈ A ∧ Median A x d := mem_filter
lemma mem_edges : d ∈ edges A ↔ d ∈ dirs A ∧ (mids A d).Nonempty := mem_filter
lemma mem_corners : x ∈ corners A ↔ x ∈ A ∧ ¬∃ d ∈ edges A, Median A x d := mem_filter

lemma edge_unit (he : d ∈ edges A) : ‖d‖ = 1 := dirs_unit (mem_edges.mp he).1
lemma edge_ne (he : d ∈ edges A) : d ≠ 0 := unit_ne (edge_unit he)
lemma corner_sub (A : Finset Pt) : corners A ⊆ A := filter_subset _ _
lemma mid_sub (A : Finset Pt) (d : Pt) : mids A d ⊆ A := filter_subset _ _
lemma mid_face (hy : y ∈ mids A d) : y ∈ face A d :=
  mem_face.mpr ⟨mid_sub _ _ hy,(mem_mids.mp hy).2.1.1⟩

lemma Median.mem_edge (hm : Median A x d) (hx : x ∈ A) (hd : ‖d‖ = 1) : d ∈ edges A :=
  mem_edges.mpr ⟨hm.1.2.mem_dirs hx hd,x,mem_mids.mpr ⟨hx,hm⟩⟩

lemma Median.zero (hm : Median A x d) (hs : Supports A x v) : cr v d = 0 := by
  have h₁ := hm.1.2.side hs
  have h₂ := hm.2.side hs
  rw [cr_neg] at h₂
  linarith

lemma Median.unique (hm : Median A x d) (hs : Supports A x v) (ha : Full A)
    (hd : ‖d‖ = 1) (hv : ‖v‖ = 1) : d = v :=
  hs.parallel_eq hm.1.1 ha hv hd (hm.zero hs)

lemma Median.only (hm : Median A x d) (hs : Supports A x v) (ha : Full A)
    (hd : d ≠ 0) (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ v = t • d :=
  hm.1.1.parallel_pos hs ha hd hv (by rw [cr_flip,hm.zero hs,neg_zero])

lemma count_corners (ha : Full A) :
    cnt (corners A) + ∑ d ∈ edges A, cnt (mids A d) = cnt A := by
  unfold mids
  rw [cnt_swap (edges A) A (fun d x => Median A x d)]
  let p (x) := ∃ d ∈ edges A, Median A x d
  have h (x : Pt) : cnt ((edges A).filter fun d => Median A x d) = if p x then 1 else 0 := by
    split
    · rename_i hp
      obtain ⟨d,hd,hm⟩ := hp
      refine cnt_eq_one ⟨d,mem_filter.mpr ⟨hd,hm⟩⟩ ?_
      intro e v he hv
      obtain ⟨he,hm⟩ := mem_filter.mp he
      obtain ⟨hv,hn⟩ := mem_filter.mp hv
      exact hm.unique hn.1.1 ha (edge_unit he) (edge_unit hv)
    rename_i hp
    have he : ((edges A).filter fun d => Median A x d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      exact hp ⟨e,mem_filter.mp he⟩
    rw [he,cnt_empty]
  simp_rw [h]
  rw [← cnt_filter,add_comm]
  exact cnt_split p A

lemma get_tail (ha : A.Nonempty) (d : Pt) : ∃ x, Tail A d x := by
  obtain ⟨x,hx,h⟩ := (face A d).exists_min_image (ip d) (face_ne ha d)
  exact ⟨x,hx,h⟩

lemma get_head (ha : A.Nonempty) (d : Pt) : ∃ x, Head A d x := by
  obtain ⟨x,hx,h⟩ := (face A d).exists_max_image (ip d) (face_ne ha d)
  exact ⟨x,hx,h⟩

lemma Tail.no_back (h : Tail A d x) (hd : d ≠ 0) : ¬Forward A x (-d) := by
  rintro ⟨y,hy,ht⟩
  have he := Along.unrev (d:=d) ht
  have hf := he.rev_face (mem_face.mp h.1).2 hy
  exact (h.2 y hf).not_gt ((along_iff hd (face_same hf h.1)).mpr he)

lemma Head.no_front (h : Head A d x) (hd : d ≠ 0) : ¬Forward A x d := by
  rintro ⟨y,hy,ht⟩
  have he := Along.face_mem ht (mem_face.mp h.1).2 hy
  exact (h.2 y he).not_gt ((along_iff hd (face_same h.1 he)).mpr ht)

lemma Tail.corner (h : Tail A d x) (ha : Full A) (hd : ‖d‖ = 1) : x ∈ corners A := by
  refine mem_corners.mpr ⟨face_sub _ _ h.1,?_⟩
  rintro ⟨e,he,hm⟩
  obtain rfl := hm.unique (mem_face.mp h.1).2 ha (edge_unit he) hd
  exact h.no_back (unit_ne hd) hm.2

lemma Head.corner (h : Head A d x) (ha : Full A) (hd : ‖d‖ = 1) : x ∈ corners A := by
  refine mem_corners.mpr ⟨face_sub _ _ h.1,?_⟩
  rintro ⟨e,he,hm⟩
  obtain rfl := hm.unique (mem_face.mp h.1).2 ha (edge_unit he) hd
  exact h.no_front (unit_ne hd) hm.1.2

lemma Tail.along (h : Tail A d x) (hd : d ≠ 0) (hy : y ∈ mids A d) : Along d x y := by
  have hf := mid_face hy
  refine (along_iff hd (face_same h.1 hf)).mp (lt_of_le_of_ne (h.2 _ hf) ?_)
  intro he
  obtain rfl := along_inj hd (face_same h.1 hf) he
  exact h.no_back hd (mem_mids.mp hy).2.2

lemma Head.along (h : Head A d x) (hd : d ≠ 0) (hy : y ∈ mids A d) : Along (-d) x y := by
  have hf := mid_face hy
  refine Along.rev ((along_iff hd (face_same hf h.1)).mp (lt_of_le_of_ne (h.2 _ hf) ?_))
  intro he
  obtain rfl := along_inj hd (face_same hf h.1) he
  exact h.no_front hd (mem_mids.mp hy).2.1.2

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

variable {A : Finset Pt} {d e x y v : Pt}

lemma face_corners (ha : Full A) (hd : ‖d‖ = 1) :
    cnt ((corners A).filter fun x => Supports A x d) ≤ 2 := by
  obtain ⟨b,hb⟩ := get_head ha.ne d
  obtain ⟨a,ha⟩ := get_tail ha.ne d
  refine le_trans (cnt_le ?_) (cnt_pair a b)
  intro x hx
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  have h := mem_corners.mp hx
  have hf := mem_face.mpr ⟨h.1,hs⟩
  simp only [mem_insert,mem_singleton]
  by_contra! hne
  have h₁ : Along d a x := (along_iff (unit_ne hd) (face_same ha.1 hf)).mp
    (lt_of_le_of_ne (ha.2 _ hf) fun he => hne.1 (along_inj (unit_ne hd) (face_same ha.1 hf) he).symm)
  have h₂ : Along d x b := (along_iff (unit_ne hd) (face_same hf hb.1)).mp
    (lt_of_le_of_ne (hb.2 _ hf) fun he => hne.2 (along_inj (unit_ne hd) (face_same hf hb.1) he))
  have hm : Median A x d :=
    ⟨⟨hs,b,face_sub _ _ hb.1,h₂⟩,a,face_sub _ _ ha.1,h₁.rev⟩
  exact h.2 ⟨d,hm.mem_edge h.1 hd,hm⟩

lemma Tail.launch (h : Tail A d x) (hd : d ∈ edges A) : Launch A x d := by
  obtain ⟨y,hy⟩ := (mem_edges.mp hd).2
  exact ⟨(mem_face.mp h.1).2,y,mid_sub _ _ hy,h.along (edge_ne hd) hy⟩

lemma edge_four (ha : Full A) (hd : d ∈ edges A) : 4 ≤ cnt A := by
  obtain ⟨a,h₁⟩ := get_tail ha.ne d
  obtain ⟨b,h₂⟩ := get_head ha.ne d
  obtain ⟨y,hy⟩ := (mem_edges.mp hd).2
  have hf := mid_face hy
  have hl := (along_iff (edge_ne hd) (face_same h₁.1 hf)).mpr (h₁.along (edge_ne hd) hy)
  have hr := (along_iff (edge_ne hd) (face_same hf h₂.1)).mpr (h₂.along (edge_ne hd) hy).unrev
  have hay : a ≠ y := by intro h; rw [h] at hl; exact lt_irrefl _ hl
  have hyb : y ≠ b := by intro h; rw [h] at hr; exact lt_irrefl _ hr
  have hab : a ≠ b := by intro h; rw [h] at hl; linarith
  have hs : ({a,y,b} : Finset Pt) ⊆ face A d := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact h₁.1
    · exact hf
    · exact h₂.1
  have hc : 3 ≤ cnt (face A d) := by
    have h := cnt_le hs
    simpa [cnt,hay,hyb,hab] using h
  obtain ⟨z,hz,ht⟩ := (mem_face.mp hf).2.strict ha (edge_ne hd)
  have hn : z ∉ face A d := by
    intro hh
    rw [cr_sub,face_same hh hf,sub_self] at ht
    exact lt_irrefl _ ht
  have hu := cnt_union_le (face_sub A d) (singleton_subset_iff.mpr hz)
    (disjoint_singleton_right.mpr hn)
  rw [cnt_insert_one] at hu
  linarith

lemma get_between (ha : Full A) (hd : d ≠ 0) (ht : ¬Thin A) :
    ∃ z ∈ A, Between A z d := by
  obtain ⟨l,r,h⟩ := get_span ha hd
  have hh : (midRows A d l r).Nonempty := by
    by_contra hn
    have he := h.count
    rw [not_nonempty_iff_eq_empty.mp hn,cnt_empty] at he
    exact ht ⟨d,hd,by linarith⟩
  obtain ⟨u,hu⟩ := hh
  obtain ⟨hu,hl,hr⟩ := h.mid.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_levels.mp hu
  exact ⟨z,hz,h.between hl hr⟩

/-- Use the tail if a later edge turns through an angle less than π.
Only an edge lacking such a partner is allowed to use the head. -/
def Grant (A : Finset Pt) (d x : Pt) :=
  (Tail A d x ∧ ∃ z ∈ A, OneSide A z (-d)) ∨
  (Head A d x ∧ (∀ e ∈ edges A, cr d e ≤ 0) ∧ ∃ z ∈ A, OneSide A z d)

lemma grant_exists (ha : Full A) (h : ¬(4 ≤ cnt A ∧ Thin A)) (hd : d ∈ edges A) :
    ∃ x, Grant A d x := by
  obtain ⟨x,hx⟩ := get_tail ha.ne d
  by_cases hh : ∃ e ∈ edges A, 0 < cr d e
  · obtain ⟨e,he,hpos⟩ := hh
    obtain ⟨z,hz⟩ := (mem_edges.mp he).2
    refine ⟨x,Or.inl ⟨hx,z,mid_sub _ _ hz,?_⟩⟩
    intro v hv hs
    obtain ⟨t,ht,rfl⟩ := (mem_mids.mp hz).2.only hs ha (edge_ne he) hv
    rw [smul_cr,cr_neg,cr_flip e,neg_neg]
    exact mul_pos ht hpos
  push Not at hh
  obtain ⟨z,hz,hb⟩ := get_between ha (edge_ne hd) (fun ht => h ⟨edge_four ha hd,ht⟩)
  rcases hb.side ha (edge_ne hd) with hs|hs
  · obtain ⟨y,hy⟩ := get_head ha.ne d
    exact ⟨y,Or.inr ⟨hy,hh,z,hz,hs⟩⟩
  exact ⟨x,Or.inl ⟨hx,z,hz,hs⟩⟩

lemma Grant.corner (h : Grant A d x) (ha : Full A) (hd : d ∈ edges A) : x ∈ corners A :=
  h.elim (fun h => h.1.corner ha (edge_unit hd)) (fun h => h.1.corner ha (edge_unit hd))

lemma Grant.unique (ha : Full A) (hd : d ∈ edges A) (he : e ∈ edges A)
    (h : Grant A d x) (k : Grant A e x) : d = e := by
  rcases h with ⟨h,_⟩|⟨h,h₁,_⟩ <;> rcases k with ⟨k,_⟩|⟨k,h₂,_⟩
  · exact (k.launch he).unique (h.launch hd) ha (edge_unit he) (edge_unit hd)
  · exact (mem_face.mp k.1).2.parallel_eq (mem_face.mp h.1).2 ha (edge_unit he)
      (edge_unit hd) (le_antisymm (h₂ d hd) ((h.launch hd).2.side (mem_face.mp k.1).2))
  · exact ((mem_face.mp h.1).2.parallel_eq (mem_face.mp k.1).2 ha (edge_unit hd)
      (edge_unit he) (le_antisymm (h₁ e he) ((k.launch he).2.side (mem_face.mp h.1).2))).symm
  · have hh := h₁ e he
    have hk := h₂ d hd
    rw [cr_flip] at hh
    exact (mem_face.mp k.1).2.parallel_eq (mem_face.mp h.1).2 ha (edge_unit he)
      (edge_unit hd) (by linarith)

lemma assign (ha : Full A) (h : ¬(4 ≤ cnt A ∧ Thin A)) :
    ∃ f : Pt → Pt, (∀ d ∈ edges A, Grant A d (f d)) ∧ Set.InjOn f (edges A) := by
  have hex : ∀ d, ∃ x, d ∈ edges A → Grant A d x := by
    intro d
    by_cases hd : d ∈ edges A
    · obtain ⟨x,hx⟩ := grant_exists ha h hd
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (hd h).elim⟩
  choose f hf using hex
  refine ⟨f,hf,?_⟩
  intro d hd e he hh
  exact Grant.unique ha hd he (hf _ hd) (hh.symm ▸ hf _ he)

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

def hits (A B : Finset Pt) (x : Pt) := B.filter fun b => Exposed (A+B) (x+b)
def excess (A B : Finset Pt) (x : Pt) := cnt (hits A B x) - 1
def Charged (A B : Finset Pt) (x b : Pt) :=
  ∃ d ∈ dirs B, Launch B b d ∧ Supports A x d

variable {A B : Finset Pt} {x b c v w : Pt}

lemma mem_hits : b ∈ hits A B x ↔ b ∈ B ∧ Exposed (A+B) (x+b) := mem_filter
lemma hits_sub (A B : Finset Pt) (x : Pt) : hits A B x ⊆ B := filter_subset _ _

lemma hit_skin (hx : x ∈ A) (hb : b ∈ hits A B x) : b ∈ skin B := by
  obtain ⟨hb,v,hv,h⟩ := mem_hits.mp hb
  exact mem_skin.mpr ⟨hb,v,hv,h.right hx⟩

lemma charge_of_move (hb : b ∈ B) (hv : v ≠ 0) (hs : Supports A x v) (ht : Supports B b v)
    (hf : Forward B b v) : Charged A B x b := by
  have h := Launch.normalize (x:=b) (d:=v) ⟨ht,hf⟩ hv
  exact ⟨_,h.2.mem_dirs hb (ray_unit hv),h,hs.smul (inv_nonneg.mpr (norm_nonneg _))⟩

lemma charge_turn (hg : Full B) (hb : b ∈ B) (hc : c ∈ B) (hne : b ≠ c)
    (hv : v ≠ 0) (h₁ : Supports A x v) (h₂ : Supports A x w)
    (h₃ : Supports B b v) (h₄ : Supports B c w)
    (ht : 0 < cr v w) : Charged A B x b := by
  have htw : 0 ≤ cr (c-b) w := by
    rw [cr_flip,← neg_sub b c,cr_neg,neg_neg]
    exact h₄.diff hb
  rcases (h₃.diff hc).eq_or_lt with he|hl
  · obtain ⟨t,ht'⟩ := parallel hv he.symm
    have hh : 0 < t := by
      rw [ht',smul_cr] at htw
      apply lt_of_le_of_ne (nonneg_of_mul_nonneg_left htw ht)
      intro hh
      rw [← hh,zero_smul] at ht'
      exact hne (sub_eq_zero.mp ht').symm
    exact charge_of_move hb hv h₁ h₃ ⟨c,hc,t,hh,ht'⟩
  have hs := h₁.between h₂ ht hl.le htw
  obtain ⟨d,hd,hm⟩ := launch_of_exposed hg (x:=b) (mem_skin.mpr ⟨hb,v,hv,h₃⟩)
  exact ⟨d,hd,hm,h₁.between hs hl (hm.2.side h₃) (hm.1.diff hc)⟩

lemma charge_parallel (hb : b ∈ B) (hc : c ∈ B) (hne : b ≠ c)
    (hv : v ≠ 0) (hs : Supports A x v) (h₁ : Supports B b v) (h₂ : Supports B c v) :
    Charged A B x b ∨ Charged A B x c := by
  have he := le_antisymm (h₁ c hc) (h₂ b hb)
  rcases lt_or_gt_of_ne (show ip v b ≠ ip v c from fun hh => hne (along_inj hv he hh)) with hl|hl
  · exact Or.inl (charge_of_move hb hv hs h₁ ⟨c,hc,(along_iff hv he).mp hl⟩)
  exact Or.inr (charge_of_move hc hv hs h₂ ⟨b,hb,(along_iff hv he.symm).mp hl⟩)

lemma charge_pair (ha : Full A) (hg : Full B) (hx : x ∈ A) (hb : b ∈ hits A B x)
    (hc : c ∈ hits A B x) (hne : b ≠ c) : Charged A B x b ∨ Charged A B x c := by
  obtain ⟨hb,v,hv,h⟩ := mem_hits.mp hb
  obtain ⟨hc,w,hw,k⟩ := mem_hits.mp hc
  have h₁ := h.left hb
  have h₂ := k.left hc
  have h₃ := h.right hx
  have h₄ := k.right hx
  rcases lt_trichotomy (cr v w) 0 with hl|he|hl
  · rw [cr_flip,neg_lt_zero] at hl
    exact Or.inr (charge_turn hg hc hb hne.symm hw h₂ h₁ h₄ h₃ hl)
  · obtain ⟨t,ht,rfl⟩ := h₁.parallel_pos h₂ ha hv hw he
    exact charge_parallel hb hc hne hv h₁ h₃ (h₄.unscale ht)
  exact Or.inl (charge_turn hg hb hc hne hv h₁ h₂ h₃ h₄ hl)

/-- Of the points b giving boundary sums x+b, all but at most one
have an outgoing direction that also supports A at x. -/
lemma charge_count (ha : Full A) (hg : Full B) (hx : x ∈ A) :
    excess A B x ≤ cnt ((skin B).filter (Charged A B x)) := by
  have h₁ : cnt ((hits A B x).filter fun b => ¬Charged A B x b) ≤ 1 := by
    apply cnt_single
    intro b c hb hc
    obtain ⟨hb,hm⟩ := mem_filter.mp hb
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    by_contra hne
    exact (charge_pair ha hg hx hb hc hne).elim hm hn
  have h₂ : (hits A B x).filter (Charged A B x) ⊆ (skin B).filter (Charged A B x) := by
    intro b hb
    obtain ⟨hb,hm⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hit_skin hx hb,hm⟩
  unfold excess
  linarith [cnt_le h₂,cnt_split (Charged A B x) (hits A B x)]

lemma arc_bound (ha : Full A) (hg : Full B) :
    ∑ x ∈ corners A, excess A B x ≤ 2*rim B := by
  apply le_trans (sum_le_sum fun x hx => charge_count ha hg (corner_sub _ hx))
  rw [cnt_swap (corners A) (skin B) (Charged A B),hg.rim_eq,mul_comm]
  have hh : ∑ _ ∈ skin B, (2:ℝ) = cnt (skin B)*2 := by rw [sum_const,nsmul_eq_mul,cnt]
  rw [← hh]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨d,hd,h⟩ := launch_of_exposed hg hb
  apply le_trans _ (face_corners ha (dirs_unit hd))
  apply cnt_le
  intro x hx
  obtain ⟨hx,e,he,hl,hs⟩ := mem_filter.mp hx
  obtain rfl := h.unique hl hg (dirs_unit hd) (dirs_unit he)
  exact mem_filter.mpr ⟨hx,hs⟩

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

variable {A B : Finset Pt} {d x y z b c : Pt}

def Pushed (A : Finset Pt) (d x z : Pt) :=
  (OneSide A z d ∨ OneSide A z (-d)) ∧
  ∀ y ∈ mids A d, ∀ v : Pt, v ≠ 0 → Supports A z v → cr v (y-x) < 0

lemma Grant.pushed (h : Grant A d x) (hd : d ∈ edges A) :
    ∃ z ∈ A, Pushed A d x z := by
  rcases h with ⟨h,z,hz,hs⟩|⟨h,_,z,hz,hs⟩
  · refine ⟨z,hz,Or.inr hs,?_⟩
    intro y hy v hv ht
    obtain ⟨t,hl,hh⟩ := h.along (edge_ne hd) hy
    have := hs v hv ht
    rw [cr_neg,neg_pos] at this
    rw [hh,cr_smul]
    exact mul_neg_of_pos_of_neg hl this
  refine ⟨z,hz,Or.inl hs,?_⟩
  intro y hy v hv ht
  obtain ⟨t,hl,hh⟩ := h.along (edge_ne hd) hy
  rw [hh,cr_smul,cr_neg]
  exact mul_neg_of_pos_of_neg hl (neg_neg_of_pos (hs v hv ht))

lemma Pushed.unique (h : Pushed A d x z) (hz : z ∈ A) (hd : d ≠ 0)
    (hb : b ∈ hits A B z) (hc : c ∈ hits A B z) (he : cr d b = cr d c) : b = c := by
  obtain ⟨hb,v,hv,hs⟩ := mem_hits.mp hb
  obtain ⟨hc,w,hw,ht⟩ := mem_hits.mp hc
  rcases h.1 with h|h
  · exact (hs.right hz).same_side (ht.right hz) hb hc hd he
      (h _ hv (hs.left hb)) (h _ hw (ht.left hc))
  exact (hs.right hz).same_side (ht.right hz) hb hc (neg_ne_zero.mpr hd)
    (by rw [neg_cr,neg_cr,he]) (h _ hv (hs.left hb)) (h _ hw (ht.left hc))

/-- The hits at z that do not lie on the face of B in direction d. -/
def spare (A B : Finset Pt) (d z : Pt) := (hits A B z).filter fun b => ¬Supports B b d

lemma spare_sub (A B : Finset Pt) (d z : Pt) : spare A B d z ⊆ hits A B z :=
  filter_subset _ _

lemma Pushed.spare_count (h : Pushed A d x z) (hz : z ∈ A) (hd : d ≠ 0) (B : Finset Pt) :
    excess A B z ≤ cnt (spare A B d z) := by
  have hh : cnt ((hits A B z).filter fun b => Supports B b d) ≤ 1 := by
    apply cnt_single
    intro b c hb hc
    obtain ⟨hb,hm⟩ := mem_filter.mp hb
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    exact h.unique hz hd hb hc (le_antisymm (hm _ (hits_sub _ _ _ hc)) (hn _ (hits_sub _ _ _ hb)))
  unfold excess spare
  linarith [cnt_split (fun b => Supports B b d) (hits A B z)]

lemma spare_core (ha : Full A) (hd : d ≠ 0) (B : Finset Pt) (z : Pt) :
    mids A d + spare A B d z ⊆ core (A+B) := by
  intro p hp
  obtain ⟨y,hy,b,hb,rfl⟩ := mem_add.mp hp
  obtain ⟨hy,hm⟩ := mem_mids.mp hy
  obtain ⟨hb,hn⟩ := mem_filter.mp hb
  have hb' := hits_sub _ _ _ hb
  refine mem_core.mpr ⟨add_mem_add hy hb',?_⟩
  rintro ⟨v,hv,hs⟩
  obtain ⟨t,ht,rfl⟩ := hm.only (hs.left hb') ha hd hv
  exact hn ((hs.right hy).unscale ht)

/-- The second summands of the extra interior points have distinct
heights, so the whole Cartesian product is counted. -/
lemma Pushed.product (h : Pushed A d x z) (hz : z ∈ A) (hd : d ≠ 0) (B : Finset Pt) :
    cnt (mids A d + spare A B d z) = cnt (mids A d) * cnt (spare A B d z) := by
  unfold cnt
  rw [← Nat.cast_mul]
  congr 1
  refine card_add_iff.mpr ?_
  rintro ⟨y,b⟩ ⟨hy,hb⟩ ⟨w,c⟩ ⟨hw,hc⟩ he
  change y+b = w+c at he
  have hh := congrArg (cr d) he
  rw [cr_add,cr_add,face_same (mid_face hy) (mid_face hw)] at hh
  have heq := h.unique hz hd (spare_sub _ _ _ _ hb) (spare_sub _ _ _ _ hc) (add_left_cancel hh)
  change b = c at heq
  subst c
  exact Prod.ext (add_right_cancel he) rfl

lemma Pushed.disjoint (h : Pushed A d x z) (hz : z ∈ A) (B : Finset Pt) :
    Disjoint ({x} + B) (mids A d + spare A B d z) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨y,hy,b,hb,rfl⟩ := mem_add.mp hq
  obtain ⟨u,hu,c,hc,he⟩ := mem_add.mp hp
  obtain rfl := mem_singleton.mp hu
  obtain ⟨hb,v,hv,hs⟩ := mem_hits.mp (spare_sub _ _ _ _ hb)
  have hh := h.2 y hy v hv (hs.left hb)
  have ht := (hs.right hz).diff hc
  have hdiff : c-b = y-u := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm c] using he
  rw [hdiff] at ht
  exact hh.not_ge ht

def base (A B : Finset Pt) (x : Pt) := {x} + (B.filter fun b => ¬Exposed (A+B) (x+b))

lemma base_sub (B : Finset Pt) (hx : x ∈ A) : base A B x ⊆ core (A+B) := by
  intro z hz
  obtain ⟨u,hu,b,hb,rfl⟩ := mem_add.mp hz
  obtain rfl := mem_singleton.mp hu
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact mem_core.mpr ⟨add_mem_add hx hb,he⟩

lemma base_count (A B : Finset Pt) (x : Pt) : cnt B - cnt (hits A B x) ≤ cnt (base A B x) := by
  have h : cnt (B.filter fun b => ¬Exposed (A+B) (x+b)) ≤ cnt (base A B x) := by
    refine cnt_inj (fun b => x+b) (fun _ hb => add_mem_add (mem_singleton_self _) hb)
      (fun _ _ _ _ => add_left_cancel)
  unfold hits
  linarith [cnt_split (fun b => Exposed (A+B) (x+b)) B]

lemma Pushed.extra (h : Pushed A d x z) (ha : Full A) (hz : z ∈ A)
    (hx : x ∈ A) (hd : d ≠ 0) (B : Finset Pt) :
    cnt B - cnt (hits A B x) + cnt (mids A d) * excess A B z ≤ cnt (core (A+B)) := by
  have hsub : base A B x ⊆ {x} + B := add_subset_add Subset.rfl (filter_subset _ _)
  have hh := cnt_union_le (base_sub B hx) (spare_core ha hd B z)
    (Disjoint.mono_left hsub (h.disjoint hz B))
  rw [h.product hz hd B] at hh
  exact le_trans (add_le_add (base_count A B x)
    (mul_le_mul_of_nonneg_left (h.spare_count hz hd B) (cnt_nn _))) hh

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset

variable {A B : Finset Pt} {x d : Pt}

/-- A common lower bound on all excesses. It can be negative. -/
def lack (A B : Finset Pt) := cnt B - 1 - cnt (core (A+B))

lemma excess_min (hx : x ∈ A) (B : Finset Pt) : lack A B ≤ excess A B x := by
  unfold lack excess
  linarith [(base_count A B x).trans (cnt_le (base_sub B hx))]

lemma Grant.credit (h : Grant A d x) (ha : Full A) (hd : d ∈ edges A) (B : Finset Pt) :
    cnt (mids A d) * lack A B ≤ excess A B x - lack A B := by
  obtain ⟨z,hz,hp⟩ := h.pushed hd
  have hu := hp.extra ha hz (corner_sub _ (h.corner ha hd)) (edge_ne hd) B
  have hh := mul_le_mul_of_nonneg_left (excess_min hz B) (cnt_nn (mids A d))
  unfold excess lack at *
  linarith

lemma lack_count (ha : Full A) (hg : Full B) (h : ¬(4 ≤ cnt A ∧ Thin A)) :
    cnt A * lack A B ≤ 2 * rim B := by
  obtain ⟨f,hf,hi⟩ := assign ha h
  let g (x) := excess A B x - lack A B
  have hs : (edges A).image f ⊆ corners A := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (hf d hd).corner ha hd
  have hh := sum_le_sum_of_subset_of_nonneg (f:=g) hs
    (fun x hx _ => sub_nonneg.mpr (excess_min (corner_sub A hx) B))
  rw [sum_image hi] at hh
  have ht := (sum_le_sum (fun d hd => (hf d hd).credit ha hd B)).trans hh
  unfold g at ht
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,← cnt] at ht
  rw [← count_corners ha,add_mul]
  linarith [arc_bound ha hg]

lemma lack_mix (ha : Full A) (hg : Full B) (he : core A = ∅) :
    rim B - mix A B ≤ lack A B := by
  have hh := rim_add ha hg.ne
  have hc := ha.add hg.ne
  rw [ha.rim_eq,hg.rim_eq,hc.rim_eq] at hh
  rw [mix,hollow_weight ha he,hg.weight_eq,hc.weight_eq,lack,hg.rim_eq]
  have hu := cnt_skin_core A
  rw [he,cnt_empty] at hu
  linarith [cnt_skin_core B,cnt_skin_core (A+B)]

lemma hollow_credit (ha : Full A) (hg : Full B) (he : core A = ∅)
    (h : ¬(4 ≤ cnt A ∧ Thin A)) :
    (cnt A - 2) / cnt A * rim B ≤ mix A B := by
  have h₁ := mul_le_mul_of_nonneg_left (lack_mix ha hg he) (cnt_nn A)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith [ha.three] : 0 < cnt A)]
  linarith [lack_count ha hg h]

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset Profile

/-- A profile can be built by peeling entire boundaries, with a last
fractional step for a full-dimensional set with no interior points. -/
inductive Fits : Finset Pt → Profile → Prop where
  | flat {A} : Flat A → Fits A (tip (rim A))
  | peel {A P} : Full A → (core A).Nonempty → Fits (core A) P →
      Fits A (seg (rim A) 1 P)
  | thin {A} : Full A → core A = ∅ → (4 ≤ cnt A ∧ Thin A) →
      Fits A (seg (rim A) (1/2) (tip (cnt A-4)))
  | hollow {A} : Full A → core A = ∅ → ¬(4 ≤ cnt A ∧ Thin A) →
      Fits A (seg (rim A) ((cnt A-2)/cnt A) (tip 0))

variable {A B : Finset Pt} {P Q : Profile} {d : Pt}

lemma get_fit (A : Finset Pt) : ∃ P, Fits A P := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : Flat A
    · exact ⟨_,Fits.flat ha⟩
    have hf : Full A := ha
    by_cases hh : (core A).Nonempty
    · obtain ⟨P,hp⟩ := ih (core A) ⟨core_sub A,fun hs => (core_smaller hf.ne).not_ge (card_le_card hs)⟩
      exact ⟨_,Fits.peel hf hh hp⟩
    have he := not_nonempty_iff_eq_empty.mp hh
    by_cases ht : 4 ≤ cnt A ∧ Thin A
    · exact ⟨_,Fits.thin hf he ht⟩
    exact ⟨_,Fits.hollow hf he ht⟩

lemma Fits.start (h : Fits A P) : P.level = rim A := by cases h <;> rfl

lemma Fits.proper (h : Fits A P) : P.valid := by
  induction h with
  | flat => trivial
  | peel _ _ _ ih => exact ⟨one_pos,ih⟩
  | thin => exact ⟨by norm_num,trivial⟩
  | hollow ha =>
    have ht := ha.three
    exact ⟨div_pos (by linarith) (by linarith),trivial⟩

lemma Fits.positive (h : Fits A P) (ha : Full A) : 0 < P.depth := by
  have hh := h.proper
  cases h with
  | flat he => exact (ha he).elim
  | peel | thin | hollow => exact add_pos_of_pos_of_nonneg hh.1 (valid.depth_nonneg hh.2)

lemma hollow_rim (ha : Full A) (he : core A = ∅) : rim A = cnt A := by
  have hh := cnt_skin_core A
  rw [he,cnt_empty,add_zero] at hh
  exact ha.rim_eq.trans hh

lemma Fits.area (h : Fits A P) : P.mass = weight A := by
  induction h with
  | flat hf => exact hf.weight_eq.symm
  | peel ha _ h ih =>
    rw [mass,h.start,ih,ha.peel]; ring
  | thin ha he =>
    rw [mass,mass,level,hollow_rim ha he,hollow_weight ha he]; ring
  | hollow ha he =>
    have ht := ha.three
    rw [mass,mass,level,hollow_rim ha he,hollow_weight ha he,add_zero,add_zero,
      div_mul_cancel₀ _ (by linarith)]

lemma Fits.depth_bound (h : Fits A P) (hne : A.Nonempty) (hd : d ≠ 0) :
    2*P.depth ≤ width A d - 1 := by
  induction h with
  | flat =>
    obtain ⟨x,hx⟩ := hne
    have hu := cnt_one (show (levels _ d).Nonempty from ⟨_,levels_mem d hx⟩)
    rw [depth,width]; linarith
  | peel ha hi _ ih =>
    obtain ⟨l,r,h⟩ := get_span ha hd
    rw [depth]
    linarith [h.less hd,ih hi]
  | thin ha =>
    obtain ⟨l,r,h⟩ := get_span ha hd
    rw [depth,depth]; linarith [h.width_min]
  | @hollow A ha he h =>
    obtain ⟨l,r,hb⟩ := get_span ha hd
    have hp : 0 < cnt A := by linarith [ha.three]
    rw [depth,depth,add_zero]
    by_cases ht : width A d ≤ 2
    · have hh : cnt A < 4 := lt_of_not_ge fun hh => h ⟨hh,d,hd,ht⟩
      have hc : (cnt A-2)/cnt A ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
      linarith [hb.width_min]
    have hh : 3 ≤ width A d := by
      unfold width cnt at ht ⊢
      have hu : 2 < #(levels A d) := by exact_mod_cast lt_of_not_ge ht
      exact_mod_cast (show 3 ≤ #(levels A d) by omega)
    have hc : (cnt A-2)/cnt A ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    linarith

lemma tip_credit (ha : Flat A) (hne : A.Nonempty) (hg : Full B) (h : Fits B Q) :
    rim A * Q.depth ≤ mix A B := by
  obtain ⟨d,hd,hh⟩ := flat_credit ha hne hg
  rw [ha.rim_eq]
  linarith [mul_le_mul_of_nonneg_right (h.depth_bound hg.ne hd) (sub_nonneg.mpr (cnt_one hne))]

lemma start_credit {a u : ℝ} (ha : Fits A (seg a u P)) (hg : Full B) (h : Fits B Q)
    (ih : ∀ P', Fits (core A) P' → (core A).Nonempty → cost P' Q ≤ mix (core A) B) :
    u*rim B + cost P Q ≤ mix A B := by
  cases ha with
  | peel ha hi h' =>
    rw [one_mul]
    exact le_trans (add_le_add le_rfl (ih _ h' hi)) (peel_credit ha hg hi)
  | thin ha he ht =>
    obtain ⟨hc,d,hd,ht⟩ := ht
    rw [tip_cost]
    have hh := mul_le_mul_of_nonneg_left (h.depth_bound hg.ne hd) (sub_nonneg.mpr hc)
    linarith [thin_credit ha hg he hd ht]
  | hollow ha he hh =>
    rw [tip_cost,zero_mul,add_zero]
    exact hollow_credit ha hg he hh

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical
open Finset Profile

variable {A B : Finset Pt} {P Q : Profile}

lemma Fits.of_flat (h : Fits A P) (ha : Flat A) : P = tip (rim A) := by
  cases h with
  | flat => rfl
  | peel hx | thin hx | hollow hx => exact (hx ha).elim

lemma Fits.as_seg (h : Fits A P) (ha : Full A) : ∃ u X, P = seg (rim A) u X := by
  cases h with
  | flat hx => exact (ha hx).elim
  | peel | thin | hollow => exact ⟨_,_,rfl⟩

lemma Fits.left_tip (h : Fits A P) (ha : Flat A) (hne : A.Nonempty) (k : Fits B Q) :
    cost P Q ≤ mix A B := by
  rw [h.of_flat ha,tip_cost]
  by_cases hb : Flat B
  · rw [k.of_flat hb,depth,mul_zero,mix,ha.weight_eq,hb.weight_eq,sub_zero,sub_zero]
    exact div_nonneg (weight_nn _) (by norm_num)
  exact tip_credit ha hne hb k

/-- The mixed surplus pays for every monotone path through the two
profiles. The induction keeps the orientation free at each step. -/
lemma cost_bound (n : ℕ) (hn : #A + #B ≤ n) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : Fits A P) (k : Fits B Q) : cost P Q ≤ mix A B := by
  induction n generalizing A B P Q with
  | zero =>
    have := card_pos.mpr ha
    omega
  | succ n ih =>
    by_cases h₁ : Flat A
    · exact h.left_tip h₁ ha k
    by_cases h₂ : Flat B
    · rw [cost_comm,mix_comm]; exact k.left_tip h₂ hb h
    obtain ⟨u,X,rfl⟩ := h.as_seg h₁
    obtain ⟨v,Y,rfl⟩ := k.as_seg h₂
    rw [cost_step]
    apply max_le
    · apply start_credit h h₂ k
      intro P hp hi
      have hh := core_smaller ha
      exact ih (by omega) hi hb hp k
    rw [cost_comm,mix_comm]
    apply start_credit k h₁ h
    intro Q hq hi
    have hh := core_smaller hb
    exact ih (by omega) hi ha hq h

theorem finite_bound (ha : Full A) (hb : Full B) :
    Real.sqrt (weight A) + Real.sqrt (weight B) ≤ Real.sqrt (weight (A+B)) := by
  obtain ⟨P,h⟩ := get_fit A
  obtain ⟨Q,k⟩ := get_fit B
  have h₁ : 0 ≤ P.mass := h.area.symm ▸ weight_nn A
  have h₂ : 0 ≤ Q.mass := k.area.symm ▸ weight_nn B
  have hh := (geometric_bound h.proper k.proper (h.positive ha) (k.positive hb) h₁ h₂).trans
    (cost_bound _ (le_refl _) ha.ne hb.ne h k)
  rw [h.area,k.area,mix] at hh
  apply Real.le_sqrt_of_sq_le
  rw [add_sq,Real.sq_sqrt (weight_nn _),Real.sq_sqrt (weight_nn _)]
  linarith

end TriSum
end

noncomputable section
namespace TriSum
open scoped Pointwise Classical Topology
open Finset
open OMA.S_arxiv_1812_04117

variable {A B : Finset Pt} {x d : Pt}

lemma flat_collinear (h : Flat A) : Collinear ℝ (A : Set Pt) := by
  obtain ⟨d,hd,he⟩ := h
  by_cases hh : A.Nonempty
  · obtain ⟨x,hx⟩ := hh
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x,d,?_⟩
    intro p hp
    obtain ⟨t,ht⟩ := parallel hd (v:=p-x) (by rw [cr_sub,he p hp x hx,sub_self])
    exact ⟨t,sub_eq_iff_eq_add.mp ht⟩
  rw [not_nonempty_iff_eq_empty.mp hh,coe_empty]
  exact collinear_empty _ _

lemma Full.not_collinear (h : Full A) : ¬ Collinear ℝ (A : Set Pt) := by
  intro hh
  obtain ⟨x,d,hd⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hh
  by_cases he : d = 0
  · obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp h.two
    obtain ⟨s,hs⟩ := hd y hy
    obtain ⟨t,ht⟩ := hd z hz
    rw [he,smul_zero] at hs ht
    exact hne (hs.trans ht.symm)
  apply h
  refine ⟨d,he,?_⟩
  intro y hy z hz
  obtain ⟨s,hs⟩ := hd y hy
  obtain ⟨t,ht⟩ := hd z hz
  change y = s • d + x at hs
  change z = t • d + x at ht
  rw [hs,ht,cr_add,cr_add,cr_smul,cr_smul,cr_self,mul_zero,mul_zero]

lemma Full.hull_interior (h : Full A) :
    (interior (convexHull ℝ (A : Set Pt))).Nonempty := by
  rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top,affineSpan_convexHull,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Pt Pt]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have hh := h.not_collinear
  rw [collinear_iff_finrank_le_one] at hh
  have hdim : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  rw [hdim]
  exact Nat.lt_of_not_ge hh

lemma Exposed.outside (h : Exposed A x) : x ∉ interior (convexHull ℝ (A : Set Pt)) := by
  obtain ⟨d,hd,hs⟩ := h
  have hl : IsLinearMap ℝ (cr d) :=
    ⟨cr_add d,fun r p => by rw [cr_smul,smul_eq_mul]⟩
  have hh : convexHull ℝ (A : Set Pt) ⊆ {p | cr d x ≤ cr d p} :=
    convexHull_min (fun _ hp => hs _ hp) (convex_halfSpace_ge hl _)
  let v : Pt := (-d.2,d.1)
  have hv : 0 < cr d v := by simpa [cr,v,ip] using ip_pos hd
  intro hx
  have hc : ContinuousAt (fun t : ℝ => x - t • v) 0 := by fun_prop
  have hu : ∀ᶠ t : ℝ in 𝓝 0, x - t • v ∈ convexHull ℝ (A : Set Pt) :=
    hc.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hx)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hm⟩ := (hp.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  have ht' : cr d x ≤ cr d (x-t • v) := hh hm
  rw [cr_sub,cr_smul] at ht'
  linarith [mul_pos ht hv]

lemma Full.support_line (ha : Full A) (hx : x ∉ interior (convexHull ℝ (A : Set Pt))) :
    Exposed A x := by
  obtain ⟨f,hf,h⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ _) hx ha.hull_interior
  let d : Pt := (-f (0,1),f (1,0))
  have hd (p : Pt) : cr d p = -f p := by
    have he : p.1 • ((1,0) : Pt) + p.2 • ((0,1) : Pt) = p := by ext <;> simp
    calc
      _ = -f (p.1 • ((1,0) : Pt) + p.2 • ((0,1) : Pt)) := by
        simp only [map_add,map_smul,smul_eq_mul,d,cr]
        ring
      _ = _ := by rw [he]
  have hn : d ≠ 0 := by
    intro hh
    apply hf
    apply ContinuousLinearMap.ext
    intro p
    have hm := hd p
    rw [hh,zero_cr] at hm
    change f p = 0
    linarith
  refine ⟨d,hn,fun p hp => ?_⟩
  rw [hd,hd]
  exact neg_le_neg (h p (subset_convexHull ℝ _ hp))

lemma Full.tr_eq (ha : Full A) : tr (A : Set Pt) = weight A := by
  have hi : (A : Set Pt) ∩ interior (convexHull ℝ (A : Set Pt)) = (core A : Set Pt) := by
    ext x
    change (x ∈ A ∧ _) ↔ x ∈ core A
    rw [mem_core]
    exact and_congr_right fun _ =>
      ⟨fun h he => he.outside h,fun h => by_contra fun hh => h (ha.support_line hh)⟩
  have hf : (A : Set Pt) ∩ frontier (convexHull ℝ (A : Set Pt)) = (skin A : Set Pt) := by
    ext x
    change (x ∈ A ∧ x ∈ closure (convexHull ℝ (A : Set Pt)) ∧
      x ∉ interior (convexHull ℝ (A : Set Pt))) ↔ x ∈ skin A
    rw [mem_skin]
    exact and_congr_right fun hx => ⟨fun h => ha.support_line h.2,
      fun h => ⟨subset_closure (subset_convexHull ℝ _ hx),h.outside⟩⟩
  rw [tr,hi,hf,Set.ncard_coe_finset,Set.ncard_coe_finset,ha.weight_eq]
  have hh := cnt_skin_core A
  unfold cnt at hh ⊢
  linarith

end TriSum
end

open scoped Pointwise Classical

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_04117.main := by
  intro A B hA hB hnA hnB
  have ha : TriSum.Full hA.toFinset := fun h => hnA (by
    simpa only [hA.coe_toFinset] using TriSum.flat_collinear h)
  have hb : TriSum.Full hB.toFinset := fun h => hnB (by
    simpa only [hB.coe_toFinset] using TriSum.flat_collinear h)
  have h := TriSum.finite_bound ha hb
  rw [← ha.tr_eq,← hb.tr_eq,← (ha.add hb.ne).tr_eq,Finset.coe_add,hA.coe_toFinset,
    hB.coe_toFinset] at h
  rw [Set.image2_add]
  exact h
