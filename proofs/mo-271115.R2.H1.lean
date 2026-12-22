import OMAReductions.R_mo_271115_R2

-- Credit: @vavo
open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shift (H : Finset G) (a : G) := H.image (fun x => x-a)

@[simp] lemma shift_size (H : Finset G) (a : G) : (shift H a).card = H.card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

@[simp] lemma shift_mem (H : Finset G) (a x : G) : x ∈ shift H a ↔ x+a ∈ H := by
  simp [shift, sub_eq_iff_eq_add]

variable [Fintype G]

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def hit (S H : Finset G) (d : G) := S.filter fun x => x+d ∈ H
lemma hit_le (S H : Finset G) (d : G) : (hit S H d).card ≤ S.card :=
  card_filter_le _ _

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

lemma total_hits (S H : Finset G) :
    ∑ d : G, (hit S H d).card = S.card * H.card := by
  simp only [hit, card_filter]
  rw [sum_comm]
  have aux (x : G) : ∑ d : G, (if x+d ∈ H then 1 else 0 : ℕ) = H.card := by
    have h := Equiv.sum_comp (Equiv.addLeft x) (fun z => (if z ∈ H then 1 else 0 : ℕ))
    refine h.trans ?_
    simp
  simp [aux]

variable {I : Type*} [Fintype I] [DecidableEq I]

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

def loadAt (A : Finset I) (V : I → Finset G) (x : G) := (A.filter fun i => x ∈ V i).card
def pairsAt (A : Finset I) (V : I → Finset G) := ∑ x, loadAt A V x * (loadAt A V x - 1)

omit [AddCommGroup G] [DecidableEq I] in
lemma atotal (A : Finset I) (V : I → Finset G) :
    ∑ x, loadAt A V x = ∑ i ∈ A, (V i).card := by
  simp only [loadAt,card_filter]
  rw [sum_comm]
  simp

omit [AddCommGroup G] in
lemma grow (A : Finset I) (V : I → Finset G) (i : I) (hi : i ∉ A) :
    pairsAt (insert i A) V = pairsAt A V + 2 * ∑ x ∈ V i, loadAt A V x := by
  have e (x : G) : loadAt (insert i A) V x = loadAt A V x + if x ∈ V i then 1 else 0 := by
    simp only [loadAt,filter_insert]
    split
    · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
    · simp
  have h (x : G) : loadAt (insert i A) V x * (loadAt (insert i A) V x - 1) =
      loadAt A V x * (loadAt A V x - 1) + 2 * (if x ∈ V i then loadAt A V x else 0) := by
    rw [e]
    split
    · cases loadAt A V x <;> simp; ring
    · simp
  unfold pairsAt
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,←sum_filter]
  simp
end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem anchor_count (S H : Finset G) (f : G → ℕ) :
    ∑ x ∈ S, ∑ y ∈ H, f (y-x) = ∑ d, (hit S H d).card * f d := by
  have aux (x : G) : ∑ d, (if x+d ∈ H then f d else 0) = ∑ y ∈ H, f (y-x) := by
    have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ H then f (y-x) else 0)
    simpa [← sum_filter] using e
  simp only [hit,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun x _ => (aux x).symm

end Gap

open Finset
namespace Gap
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem corr429 (S T : Finset G) (d : G) :
    ∑ x, (hit S T x).card * (hit S T (x+d)).card =
    ∑ y, (hit S S y).card * (hit T T (y+d)).card := by
  rw [← anchor_count S T (fun x => (hit S T (x+d)).card),
    ← anchor_count S S (fun y => (hit T T (y+d)).card)]
  refine sum_congr rfl fun s _ => ?_
  simp only [hit,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  rw [show u+(t-s+d)=t+(u-s+d) by abel]

end Gap

open Finset
namespace Gap
variable {ι G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem square592 (A : Finset ι) (z : ι → ℝ) (a m : ℝ)
    (lo : ∀ i ∈ A, 0 ≤ z i) (hi : ∀ i ∈ A, z i ≤ a)
    (hm : 0 ≤ m) (small : m ≤ ∑ i ∈ A, z i) :
    (∑ i ∈ A, z i ^ 2) + m*a ≤ (a+m) * ∑ i ∈ A, z i := by
  by_cases h : (∑ i ∈ A, z i) ≤ a
  · have aux : ∑ i ∈ A, z i ^ 2 ≤ (∑ i ∈ A, z i) * ∑ i ∈ A, z i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi'
      rw [sq]
      exact mul_le_mul_of_nonneg_right (single_le_sum lo hi') (lo i hi')
    nlinarith only [aux, mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr h)]
  have aux : ∑ i ∈ A, z i ^ 2 ≤ a * ∑ i ∈ A, z i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi' => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hi i hi') (lo i hi')
  linarith only [aux, mul_le_mul_of_nonneg_left (le_of_not_ge h) hm]

theorem greedy592 (T : Finset G) (A : Finset ι) (V : ι → Finset G)
    (a S N : ℝ) (ha : (T.card:ℝ) = a)
    (hs : ∑ i ∈ A, ((V i).card:ℝ) = S) (hn : (Fintype.card G:ℝ) = N) :
    ∃ t : G, (N-S)*a*(∑ i ∈ A, ((hit T (V i) t).card:ℝ)) +
        (∑ i ∈ A, ∑ d, ((hit T (V i) d).card:ℝ)^2) ≤ a^2*S := by
  let z := fun d i => ((hit T (V i) d).card:ℝ)
  let Z := fun d => ∑ i ∈ A, z d i
  obtain ⟨t,_,least⟩ := exists_min_image univ Z univ_nonempty
  have pos (d) (i) (_ : i ∈ A) : 0 ≤ z d i := Nat.cast_nonneg _
  have top (d) (i) (_ : i ∈ A) : z d i ≤ a := by
    unfold z
    rw [← ha]
    exact_mod_cast hit_le T (V i) d
  have avg : ∑ d, Z d = a*S := by
    unfold Z z
    rw [sum_comm]
    simp only [← Nat.cast_sum, total_hits, Nat.cast_mul, ha]
    rw [← mul_sum, hs]
  have low : 0 ≤ Z t := sum_nonneg (pos t)
  have bd := sum_le_sum (s:=univ) (fun d hd =>
    square592 A (z d) a (Z t) (pos d) (top d) low (least d hd))
  change (∑ d, ((∑ i ∈ A, (z d i)^2) + Z t*a)) ≤ ∑ d, (a+Z t)*Z d at bd
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul, hn,
    ← mul_sum, avg] at bd
  refine ⟨t, ?_⟩
  change (N-S)*a*Z t + (∑ i ∈ A, ∑ d, (z d i)^2) ≤ a^2*S
  linarith only [bd]
end Gap

namespace Gap

noncomputable def den593 (x : ℝ) : ℝ := 1+x+x^2/2

theorem step593 (y p j a b c : ℝ)
    (hy : 0 ≤ y) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (top : b ≤ den593 y) (next : a+p*b ≤ c) :
    (1-p)*((j+y)^2+y-2+a/den593 y) +
    p*((j+1+y)^2+y-2+b/den593 y) ≤
    (j+(y+p))^2+(y+p)-2+c/den593 (y+p) := by
  have dy : 0 < den593 y := by unfold den593; positivity
  have dz : 0 < den593 (y+p) := by unfold den593; positivity
  have den : (1-p)*den593 (y+p) ≤ den593 y := by
    unfold den593
    nlinarith [mul_nonneg hp (sq_nonneg y), mul_nonneg hy (sq_nonneg p),
      mul_nonneg hp (sq_nonneg p)]
  have fac : (1-p)*(a+p*b)/den593 y ≤ c/den593 (y+p) := by
    rw [div_le_div_iff₀ dy dz]
    linarith only [mul_le_mul_of_nonneg_right den (show 0 ≤ a+p*b by positivity),
      mul_le_mul_of_nonneg_right next dy.le]
  have drop := mul_le_mul_of_nonneg_left ((div_le_one dy).mpr top) (sq_nonneg p)
  simp only [div_eq_mul_inv] at fac drop ⊢
  linarith only [fac,drop]

end Gap

open Finset
namespace Gap

noncomputable def extra595 (y : ℝ) : ℕ → ℝ
  | 0 => 2+y+y^2/2
  | 1 => 1+y
  | 2 => 1
  | _ => 0

noncomputable def price595 (y : ℝ) (j : ℕ) :=
  ((j:ℝ)+y)^2+y-2+extra595 y j / den593 y

theorem add595 (y p : ℝ) (j : ℕ) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (1-p)*price595 y j + p*price595 y (j+1) ≤ price595 (y+p) j := by
  unfold price595
  rw [Nat.cast_add, Nat.cast_one]
  apply step593 _ _ _ _ _ _ hy hp
  · rcases j with _|_|_|j <;> simp only [extra595] <;> positivity
  · rcases j with _|_|j <;> simp only [extra595] <;> positivity
  · rcases j with _|_|j <;> simp only [extra595, den593] <;> nlinarith
  · rcases j with _|_|_|j <;> simp only [extra595] <;> nlinarith

variable {G I : Type*} [AddCommGroup G] [Fintype G]

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

theorem place596 (T : Finset G) (f : G → ℕ) (N y p : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (mass : (T.card:ℝ) = N*p) :
    ∃ t : G, (∑ x, price595 y (f x + if x+t ∈ T then 1 else 0)) ≤
      ∑ x, price595 (y+p) (f x) := by
  have np : 0 < N := by rw [← hn]; positivity
  let L := fun t => ∑ x, price595 y (f x + if x+t ∈ T then 1 else 0)
  obtain ⟨t,_,least⟩ := exists_min_image univ L univ_nonempty
  have avg (x : G) (_ : x ∈ univ) :
      ∑ t, price595 y (f x + if x+t ∈ T then 1 else 0) ≤
        N * price595 (y+p) (f x) := by
    let a := price595 y (f x)
    let b := price595 y (f x+1)
    have h (t : G) : price595 y (f x + if x+t ∈ T then 1 else 0) =
        a + if x+t ∈ T then b-a else 0 := by
      split <;> simp [a,b]
    have count := Equiv.sum_comp (Equiv.addLeft x) (fun d => if d ∈ T then b-a else 0)
    simp only [Equiv.coe_addLeft] at count
    simp_rw [h]
    rw [sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun z : ℝ => (∑ _ : G, a) + z) count)) ?_
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_univ, nsmul_eq_mul, hn, mass]
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left (add595 y p (f x) hy hp) np.le]
  have low := sum_le_sum least
  have high := sum_le_sum avg
  rw [sum_const,card_univ,nsmul_eq_mul,hn] at low
  rw [sum_comm,← mul_sum] at high
  exact ⟨t, le_of_mul_le_mul_left (low.trans high) np⟩

theorem finish596 (A : Finset I) (V : I → Finset G) (p : I → ℝ)
    (f : G → ℕ) (N : ℝ) (hn : (Fintype.card G:ℝ) = N)
    (hp : ∀ i, 0 ≤ p i) (mass : ∀ i, ((V i).card:ℝ) = N*p i) :
    ∃ t : I → G, (∑ x, price595 0 (f x + ∑ i ∈ A, if x+t i ∈ V i then 1 else 0)) ≤
      ∑ x, price595 (∑ i ∈ A, p i) (f x) := by
  induction A using Finset.induction_on generalizing f with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i A hi ih =>
    rw [sum_insert hi]
    have rem := sum_nonneg (s:=A) fun j _ => hp j
    obtain ⟨d,hd⟩ := place596 (V i) f N _ _ hn rem (hp i) (mass i)
    obtain ⟨u,hu⟩ := ih (fun x => f x + if x+d ∈ V i then 1 else 0)
    refine ⟨Function.update u i d, ?_⟩
    rw [add_comm (p i)]
    refine le_trans ?_ (hu.trans hd)
    apply le_of_eq
    refine sum_congr rfl fun x _ => ?_
    rw [sum_insert hi, Function.update_self, ← add_assoc]
    have same : (∑ j ∈ A, if x+Function.update u i d j ∈ V j then 1 else 0) =
        ∑ j ∈ A, if x+u j ∈ V j then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [same]
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

omit [Fintype G] [DecidableEq I] in
theorem insert599 (A : Finset I) (V : I → Finset G) (T : Finset G) (t : G) :
    (∑ x ∈ shift T (-t), loadAt A V x) = ∑ i ∈ A, (hit T (V i) t).card := by
  have move : (∑ x ∈ shift T (-t), loadAt A V x) =
      ∑ x ∈ T, loadAt A V (x- -t) := sum_image (fun _ _ _ _ h => sub_left_inj.mp h)
  rw [move]
  simp only [sub_neg_eq_add, loadAt, card_filter, hit]
  rw [sum_comm]

omit [DecidableEq I] in
theorem adjust599 (T H : Finset G) (d : G) :
    (∑ t, ((hit T (shift H d) t).card:ℝ)^2) =
      ∑ t, ((hit T H t).card:ℝ)^2 := by
  have same (t : G) : hit T (shift H d) t = hit T H (t+d) := by
    ext x
    simp only [hit, mem_filter, shift_mem, add_assoc]
  simp_rw [same]
  exact Equiv.sum_comp (Equiv.addRight d) fun t => ((hit T H t).card:ℝ)^2

end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

omit [AddCommGroup G] [DecidableEq I] in
theorem convert601 (A : Finset I) (U : I → Finset G) :
    (pairsAt A U:ℝ) = ∑ x, (loadAt A U x:ℝ)*((loadAt A U x:ℝ)-1) := by
  rw [pairsAt, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  cases loadAt A U x <;> simp

end Gap

namespace Gap

noncomputable def den609 (s : ℝ) := 1-s+s^2/5
noncomputable def g609 (s : ℝ) := 1/2-s*(2-s)/(12*den609 s)
noncomputable def f609 (s : ℝ) := g609 s/(1-s)
noncomputable def m609 (s : ℝ) := (2-2*s+3*s^2/5)/(12*(den609 s)^2)

theorem pos609 (s : ℝ) (h : s < 1) : 0 < den609 s := by
  unfold den609
  nlinarith [sq_nonneg s]

theorem coeff609 (s : ℝ) (lo : 0 ≤ s) (h : s < 1) :
    1 ≤ 2*g609 s + s*(f609 s-m609 s) := by
  have d := pos609 s h
  have v : 0 < 1-s := by linarith
  have eq : 2*g609 s+s*(f609 s-m609 s)-1 =
      s^5/(300*(den609 s)^2*(1-s)) := by
    unfold f609 g609 m609
    field_simp
    unfold den609
    ring
  exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ s^5/(300*(den609 s)^2*(1-s))))

theorem slope609 (s t : ℝ) (lo : 0 ≤ t) (h : t ≤ s) (top : s < 1) :
    g609 s ≤ g609 t ∧ g609 t ≤ g609 s + (s-t)*m609 s := by
  have a := pos609 s top
  have b := pos609 t (h.trans_lt top)
  have ss := lo.trans h
  have p := sub_nonneg.mpr h
  have diff : g609 t - g609 s =
      (s-t)*(2-s-t+3*s*t/5)/(12*den609 s*den609 t) := by
    unfold g609
    field_simp
    unfold den609
    ring
  have nz : 0 ≤ 2-s-t+3*s*t/5 := by nlinarith
  constructor
  · rw [← sub_nonneg, diff]
    positivity
  have rem : g609 s + (s-t)*m609 s - g609 t =
      (s-t)^2*(1-4*s/5+s^2/5-t*(2-2*s+3*s^2/5)/5)/(12*(den609 s)^2*den609 t) := by
    unfold g609 m609
    field_simp
    unfold den609
    ring
  have mp : 0 ≤ 2-2*s+3*s^2/5 := by nlinarith [sq_nonneg s]
  have pay : 0 ≤ 1-4*s/5+s^2/5-t*(2-2*s+3*s^2/5)/5 := by
    linarith [mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) mp, sq_nonneg s]
  rw [← sub_nonneg,rem]
  positivity

theorem slot609 (s t D E : ℝ) (lo : 0 ≤ t) (h : t ≤ s) (top : s < 1)
    (ed : E ≤ D) (nn : 0 ≤ E) :
    g609 s*(D-E) + (s-t)*(f609 s-m609 s)*D ≤
      (1-t)*(f609 s*D-f609 t*E) := by
  obtain ⟨le,tan⟩ := slope609 s t lo h top
  have eq (x : ℝ) (hx : x < 1) : (1-x)*f609 x = g609 x := by
    unfold f609
    have xp : 0 < 1-x := by linarith
    field_simp
  have dn := nn.trans ed
  linarith only [mul_le_mul_of_nonneg_right le (sub_nonneg.mpr ed),
    mul_le_mul_of_nonneg_right tan dn,
    congrArg (fun z : ℝ => z*D) (eq s top),congrArg (fun z : ℝ => z*E) (eq t (h.trans_lt top))]
end Gap

open Finset
namespace Gap
variable {I : Type*} [DecidableEq I]

noncomputable def debt610 (A : Finset I) (d : I → I → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ A, d i j

theorem cost610 (A : Finset I) (d : I → I → ℝ) (diag : ∀ i, d i i = 0)
    (i : I) (hi : i ∈ A) :
    debt610 A d - debt610 (A.erase i) d =
      (∑ j ∈ A, d i j) + ∑ j ∈ A, d j i := by
  have col (j : I) : (∑ k ∈ A, d j k) = d j i + ∑ k ∈ A.erase i, d j k :=
    (add_sum_erase A (d j) hi).symm
  have e := add_sum_erase A (fun j => ∑ k ∈ A, d j k) hi
  have aux : ∑ j ∈ A.erase i, ∑ k ∈ A, d j k =
      (∑ j ∈ A.erase i, d j i) + debt610 (A.erase i) d := by
    simp_rw [col]
    rw [sum_add_distrib]
    rfl
  rw [aux] at e
  have c := add_sum_erase A (fun j => d j i) hi
  rw [diag] at c
  unfold debt610 at *
  linarith

theorem choose610 (A : Finset I) (p : I → ℝ) (d : I → I → ℝ) (s : ℝ)
    (live : A.Nonempty) (pos : ∀ i, 0 ≤ p i) (nn : ∀ i j, 0 ≤ d i j)
    (diag : ∀ i, d i i = 0) (sum : ∑ i ∈ A, p i = s) (cap : s < 1) :
    ∃ i ∈ A, (∑ j ∈ A, d i j) ≤ (1-(∑ j ∈ A.erase i, p j)) *
      (f609 s*debt610 A d - f609 (∑ j ∈ A.erase i, p j)*debt610 (A.erase i) d) := by
  let D := debt610 A d
  let h := (f609 s-m609 s)*D
  have dn (B : Finset I) : 0 ≤ debt610 B d :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  have lhs : (∑ i ∈ A, (g609 s*((∑ j ∈ A, d i j) + ∑ j ∈ A, d j i) + p i*h)) =
      (2*g609 s + s*(f609 s-m609 s))*D := by
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, sum,
      sum_comm (f:=fun i j => d j i)]
    unfold h D debt610
    ring
  by_contra! contra
  have lower (i) (hi : i ∈ A) :
      g609 s*((∑ j ∈ A, d i j) + ∑ j ∈ A, d j i) + p i*h < ∑ j ∈ A, d i j := by
    have eq := add_sum_erase A p hi
    rw [sum] at eq
    have low : (∑ j ∈ A.erase i, p j) ≤ s := by linarith [pos i]
    have save := cost610 A d diag i hi
    have sub : debt610 (A.erase i) d ≤ debt610 A d := by
      rw [← sub_nonneg,save]
      exact add_nonneg (sum_nonneg fun j _ => nn i j) (sum_nonneg fun j _ => nn j i)
    have z := slot609 _ _ _ _ (sum_nonneg (s:=A.erase i) fun j _ => pos j) low cap sub (dn _)
    rw [save, show s-(∑ j ∈ A.erase i, p j) = p i by linarith, mul_assoc (p i)] at z
    exact z.trans_lt (contra i hi)
  have both := sum_lt_sum_of_nonempty live lower
  rw [lhs] at both
  have sp : 0 ≤ s := sum ▸ sum_nonneg fun j _ => pos j
  have ok := mul_le_mul_of_nonneg_right (coeff609 s sp cap) (dn A)
  rw [one_mul] at ok
  exact (not_lt.mpr ok) both
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def quad670 (w : I → I → ℝ) (x : I → ℝ) :=
  ∑ i, ∑ j, w i j * x i * x j
noncomputable def grad670 (w : I → I → ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, (w i j + w j i) * x j
noncomputable def step670 (x : I → ℝ) (i : I) (t : ℝ) (j : I) :=
  x j + if j=i then t else 0

theorem mass670 (x : I → ℝ) (i : I) (t : ℝ) :
    ∑ j, step670 x i t j = (∑ j, x j) + t := by
  simp [step670,sum_add_distrib]

theorem move670 (w : I → I → ℝ) (x : I → ℝ) (i : I) (t : ℝ) (diag : w i i = 0) :
    quad670 w (step670 x i t) = quad670 w x + t * grad670 w x i := by
  have row (j : I) : ∑ l, w j l * step670 x i t j * step670 x i t l =
      (∑ l, w j l * x j * x l) + t * (w j i * x j) +
      (if j=i then t * ∑ l, w i l * x l else 0) := by
    by_cases h : j=i
    · subst j
      simp only [step670, if_true, mul_add, add_mul, sum_add_distrib,
        mul_ite, mul_zero, sum_ite_eq', mem_univ, diag, zero_mul, add_zero]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intros
      ring
    simp [step670,h,mul_add,sum_add_distrib,mul_ite]
    ring
  unfold quad670 grad670
  simp_rw [row]
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true,add_mul]
  ring

theorem swap670 (w : I → I → ℝ) (x : I → ℝ) (i j : I) (t : ℝ)
    (diag : ∀ a, w a a = 0) (nn : ∀ a b, 0 ≤ w a b)
    (order : grad670 w x i ≤ grad670 w x j) (pos : 0 ≤ t) :
    quad670 w (step670 (step670 x i t) j (-t)) ≤ quad670 w x := by
  have h : grad670 w (step670 x i t) j = grad670 w x j + (w j i+w i j)*t := by
    simp [grad670,step670,mul_add,sum_add_distrib,mul_ite]
  rw [move670 _ _ _ _ (diag j),move670 _ _ _ _ (diag i),h]
  linarith only [mul_le_mul_of_nonneg_left order pos,
    mul_nonneg (add_nonneg (nn j i) (nn i j)) (sq_nonneg t)]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I]

theorem half673 (x y p q t c : ℝ) (hp : x^2=t*p) (hq : y^2=t*q)
    (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    2*t*(p*q*c) ≤ c*q*x*y+c*p*y*x := by
  apply le_of_mul_le_mul_left _ ht
  have aux : c*(x*y)*(x-y)^2 ≥ 0 := mul_nonneg (mul_nonneg hc (mul_nonneg hx hy)) (sq_nonneg _)
  have eql : (t*p)*(t*q) = x^2*y^2 := by rw [hp,hq]
  linarith only [aux,congrArg (fun z => z*c) eql,congrArg (fun z => z*(x*y*c)) hp,
    congrArg (fun z => z*(x*y*c)) hq]

end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I]

theorem mixed797 (p q y t c : ℝ) (hp : 1 ≤ t*p) (hq : y^2=t*q) (ht : 0 < t)
    (hy : 0 ≤ y) (top : y ≤ 1) (cn : 0 ≤ c) (upper : c ≤ q) :
    2*t*(p*q*c) ≤ c*q*y+c*p*y + p*q*((t*p-1)*y) := by
  have pq : q ≤ p*y := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hq,mul_le_of_le_one_left hy top,mul_le_mul_of_nonneg_right hp hy]
  have sub : 2*t*p*q ≤ q*y+p*y+q*(t*p-1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr pq),
      congrArg (fun z => p*z) hq]
  have qn := cn.trans upper
  linarith only [mul_le_mul_of_nonneg_right sub cn,
    mul_le_mul_of_nonneg_left (upper.trans pq) (mul_nonneg qn (sub_nonneg.mpr hp))]

theorem pair797 (x y p q t c : ℝ) (xp : x^2=t*p ∨ x=1 ∧ 1 ≤ t*p)
    (yq : y^2=t*q ∨ y=1 ∧ 1 ≤ t*q)
    (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (ux : x ≤ 1) (uy : y ≤ 1)
    (cn : 0 ≤ c) (cp : c ≤ p) (cq : c ≤ q) :
    2*t*(p*q*c) ≤ c*q*x*y+c*p*y*x + p*q*((t*p-x^2)*y+(t*q-y^2)*x) := by
  rcases xp with hp|⟨rfl,hp⟩ <;> rcases yq with hq|⟨rfl,hq⟩
  · rw [hp,hq]
    simpa using half673 x y p q t c hp hq ht hx hy cn
  · rw [hp]
    linarith only [mixed797 q p x t c hq hp ht hx ux cn cp]
  · rw [hq]
    linarith only [mixed797 p q y t c hp hq ht hy uy cn cq]
  · linarith only [mul_le_mul_of_nonneg_left cp (mul_nonneg (cn.trans cq) (sub_nonneg.mpr hp)),
      mul_le_mul_of_nonneg_left cq (mul_nonneg (cn.trans cp) (sub_nonneg.mpr hq))]

set_option maxHeartbeats 600000 in
theorem save797 (C w : I → I → ℝ) (p x : I → ℝ) (t : ℝ)
    (sym : ∀ i j, C i j=C j i) (cn : ∀ i j, 0 ≤ C i j) (cp : ∀ i j, C i j ≤ p i)
    (wp : ∀ i j, w i j * p i * p j = p i*p j-C i j*p j)
    (ht : 0 < t) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (cl : ∀ i, x i^2=t*p i ∨ x i=1 ∧ 1 ≤ t*p i) :
    quad670 w (fun i => p i*x i) + t*(∑ i, ∑ j, p i*p j*C i j) ≤ (∑ i, p i*x i)^2 +
      (∑ i, p i*x i)*(∑ i, p i*(t*p i-x i^2)) := by
  let L := fun i j => w i j*(p i*x i)*(p j*x j)
  let d := fun i => p i*(t*p i-x i^2)
  have one (i j) : L i j + L j i + 2*t*(p i*p j*C i j) ≤ 2*(p i*x i)*(p j*x j) +
      (p i*x i)*d j + d i*(p j*x j) := by
    unfold L d
    have e := wp j i
    rw [sym j i] at e
    linarith only [pair797 _ _ _ _ _ _ (cl i) (cl j) ht (box i).1 (box j).1 (box i).2
      (box j).2 (cn i j) (cp i j) (by rw [sym];exact cp j i),
      congrArg (fun z => z*(x i*x j)) (wp i j),congrArg (fun z => z*(x i*x j)) e]
  have v := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => one i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at v
  have c := sum_comm (s:=univ) (t:=univ) (f:=L)
  change (∑ i, ∑ j, L i j) + _ ≤ _ + _ * ∑ i, d i
  linarith only [v,c]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I]

theorem mass799 (p : I → ℝ) (s : ℝ) (hp : ∀ i, 0 < p i)
    (hs : 0 < s) (enough : s ≤ ∑ i,p i) :
    ∃ (t : ℝ) (x : I → ℝ), 0 < t ∧ (∑ i,p i*x i)=s ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i, x i^2=t*p i ∨ x i=1 ∧ 1 ≤ t*p i := by
  let T := ∑ i,(p i)⁻¹
  let f := fun t : ℝ => ∑ i,p i*min 1 (Real.sqrt (t*p i))
  have ct : Continuous f := by unfold f; fun_prop
  have zero : f 0 = 0 := by simp [f]
  have high : f T = ∑ i,p i := by
    refine sum_congr rfl fun i _ => ?_
    have h : (p i)⁻¹ ≤ T := single_le_sum (f:=fun i => (p i)⁻¹)
      (fun j _ => (inv_pos.mpr (hp j)).le) (mem_univ i)
    have ge : 1 ≤ T*p i := by
      simpa [(hp i).ne'] using mul_le_mul_of_nonneg_right h (hp i).le
    rw [min_eq_left (Real.one_le_sqrt.mpr ge),mul_one]
  have non : 0 ≤ T := sum_nonneg fun i _ => (inv_pos.mpr (hp i)).le
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc non ct.continuousOn
    (show s ∈ Set.Icc (f 0) (f T) by rw [zero,high]; exact ⟨hs.le,enough⟩)
  have pos : 0 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h,zero] at eq; exact hs.ne eq)
  refine ⟨t,fun i => min 1 (Real.sqrt (t*p i)),pos,eq,fun i =>
    ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩,fun i => ?_⟩
  rcases le_total 1 (Real.sqrt (t*p i)) with ge|le
  · exact Or.inr ⟨min_eq_left ge,Real.one_le_sqrt.mp ge⟩
  · left
    dsimp only
    rw [min_eq_right le,Real.sq_sqrt (mul_pos pos (hp i)).le]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem spread800 (p x : I → ℝ) (hp : ∀ i, 0 < p i) :
    (∑ i,p i*x i)^2 ≤ (∑ i,p i)*(∑ i,p i*x i^2) := by
  have v (i j : I) : 2*(p i*x i)*(p j*x j) ≤ p i*(p j*x j^2)+(p i*x i^2)*p j := by
    linarith only [mul_nonneg (mul_pos (hp i) (hp j)).le (sq_nonneg (x i-x j))]
  have z := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => v i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at z
  linarith only [z]

end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 600000 in
theorem trim801 (w : I → I → ℝ) (p x : I → ℝ) (diag : ∀ a, w a a = 0)
    (nn : ∀ a b, 0 ≤ w a b) (box : ∀ i, 0 ≤ x i ∧ x i ≤ p i)
    (A : Finset I) (inside : ∀ i, 0 < x i → x i < p i → i ∈ A) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ p i) ∧ (∑ i, y i) = ∑ i, x i ∧
      quad670 w y ≤ quad670 w x ∧
      (∀ i, 0 < y i → y i < p i → i ∈ A) ∧
      ∀ i j, 0 < y i → y i < p i → 0 < y j → y j < p j → i=j := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases h : ∀ i j, 0 < x i → x i < p i → 0 < x j → x j < p j → i=j
    · exact ⟨x,box,rfl,le_rfl,inside,h⟩
    push Not at h
    obtain ⟨a,b,ha,ua,hb,ub,ne⟩ := h
    have ex : ∃ i j, 0 < x i ∧ x i < p i ∧ 0 < x j ∧ x j < p j ∧
        i≠j ∧ grad670 w x i ≤ grad670 w x j := by
      rcases le_total (grad670 w x a) (grad670 w x b) with h|h
      · exact ⟨a,b,ha,ua,hb,ub,ne,h⟩
      · exact ⟨b,a,hb,ub,ha,ua,ne.symm,h⟩
    obtain ⟨i,j,hi,ui,hj,uj,hij,order⟩ := ex
    let t := min (p i-x i) (x j)
    let z := step670 (step670 x i t) j (-t)
    have ht : 0 ≤ t := le_min (sub_nonneg.mpr ui.le) hj.le
    have zi : z i=x i+t := by simp [z,step670,hij]
    have zj : z j=x j-t := by simp [z,step670,hij.symm,sub_eq_add_neg]
    have same (k) (a : k≠i) (b : k≠j) : z k=x k := by simp [z,step670,a,b]
    have bounds (k) : 0 ≤ z k ∧ z k ≤ p k := by
      by_cases a : k=i
      · subst k
        rw [zi]
        constructor <;> linarith [show t ≤ p i-x i from min_le_left _ _]
      by_cases b : k=j
      · subst k
        rw [zj]
        constructor <;> linarith [show t ≤ x j from min_le_right _ _]
      rw [same k a b]
      exact box k
    have gone : ∃ k ∈ A, z k=0 ∨ z k=p k := by
      rcases le_total (p i-x i) (x j) with hh|hh
      · exact ⟨i,inside i hi ui,Or.inr (by rw [zi,show t=_ from min_eq_left hh];ring)⟩
      · exact ⟨j,inside j hj uj,Or.inl (by rw [zj,show t=_ from min_eq_right hh];ring)⟩
    obtain ⟨k,hk,hz⟩ := gone
    have sub (l) (lo : 0 < z l) (up : z l < p l) : l ∈ A.erase k := by
      apply mem_erase.mpr
      refine ⟨by intro eq; subst l; rcases hz with h|h <;> linarith,?_⟩
      by_cases a : l=i
      · exact a.symm ▸ inside i hi ui
      by_cases b : l=j
      · exact b.symm ▸ inside j hj uj
      rw [same l a b] at lo up
      exact inside l lo up
    obtain ⟨y,by',mass,cost,inc,endp⟩ := ih _ (erase_ssubset hk) z bounds sub
    rw [show (∑ l, z l) = ∑ l, x l by unfold z;rw [mass670,mass670];ring] at mass
    exact ⟨y,by',mass,cost.trans (swap670 w x i j t diag nn order ht),
      fun i u v => mem_of_mem_erase (inc i u v),endp⟩
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem round802 (w : I → I → ℝ) (p x : I → ℝ) (diag : ∀ a, w a a = 0)
    (nn : ∀ a b, 0 ≤ w a b) (box : ∀ i, 0 ≤ x i ∧ x i ≤ p i)
    (h a b : ℝ) (hh : 0 ≤ h) (cap : ∀ i, 0 < x i → x i < p i → p i ≤ h) (ha : 0 ≤ a) :
    ∃ y : I → ℝ, (∀ i, y i=0 ∨ y i=p i) ∧ |(∑ i, y i)-(∑ i, x i)| ≤ h ∧
      quad670 w y - b*((∑ i,y i)-(∑ i,x i)) + a*((∑ i,y i)-(∑ i,x i))^2 ≤
        quad670 w x + a*h^2/4 := by
  let A := univ.filter (fun i => p i ≤ h)
  obtain ⟨z,bz,mz,qz,inc,uniq⟩ := trim801 w p x diag nn box A
    (fun i u v => mem_filter.mpr ⟨mem_univ _,cap i u v⟩)
  have pay := mul_nonneg ha (sq_nonneg h)
  by_cases all : ∀ i, z i=0 ∨ z i=p i
  · exact ⟨z,all,by simpa [mz] using hh,by rw [mz,sub_self];linarith⟩
  push Not at all
  obtain ⟨i,lo,hi⟩ := all
  have bi := bz i
  have ci := (mem_filter.mp (inc i (lt_of_le_of_ne bi.1 lo.symm) (lt_of_le_of_ne bi.2 hi))).2
  let L := grad670 w z i - b + a*(p i-2*z i)
  have ex : ∃ t, (t = -z i ∨ t = p i-z i) ∧ t*L ≤ 0 := by
    rcases le_total L 0 with l|l
    · exact ⟨p i-z i,Or.inr rfl,mul_nonpos_of_nonneg_of_nonpos (by linarith) l⟩
    · exact ⟨-z i,Or.inl rfl,mul_nonpos_of_nonpos_of_nonneg (by linarith) l⟩
  obtain ⟨t,ht,prod⟩ := ex
  refine ⟨step670 z i t,?_,?_,?_⟩
  · intro j
    by_cases h : j=i
    · subst j
      simp only [step670,if_true]
      rcases ht with e|e
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simp only [step670,if_neg h,add_zero]
    by_contra! h'
    have bj := bz j
    exact h (uniq j i (by grind) (by grind) (by grind) (by grind))
  · rw [mass670,mz,add_sub_cancel_left,abs_le]
    rcases ht with h|h <;> constructor <;> linarith
  · rw [move670 _ _ _ _ (diag i),mass670,mz,add_sub_cancel_left]
    have aux := mul_le_mul_of_nonneg_left (show 4*z i*(p i-z i) ≤ h^2 by
      nlinarith [sq_nonneg (p i-2*z i)]) ha
    unfold L at prod
    rcases ht with e|e <;> rw [e] at prod ⊢ <;> linarith only [prod,qz,aux]
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

set_option maxHeartbeats 600000 in
theorem pack612 (A : Finset I) (V : I → Finset G) (p : I → ℝ)
    (N : ℝ) (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i)
    (d : I → I → ℝ) (nn : ∀ i j, 0 ≤ d i j) (diag : ∀ i, d i i = 0)
    (bound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ((V i).card:ℝ)^2*(V j).card ≤
        (∑ t, ((hit (V i) (V j) t).card:ℝ)^2) + N^3 * p i * d i j)
    (small : ∑ i ∈ A, p i < 1) :
    ∃ U : I → Finset G, (∀ i ∈ A, ∃ t, U i = shift (V i) t) ∧
      (pairsAt A U:ℝ) ≤ 2*N*(f609 (∑ i ∈ A, p i)*debt610 A d) := by
  have np : 0 < N := by rw [← hn]; positivity
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|h
    · subst A
      exact ⟨V,by simp,by simp [pairsAt,loadAt,debt610]⟩
    obtain ⟨i,hi,last⟩ := choose610 A p d _ h (fun j => (pos j).le) nn diag rfl small
    let B := A.erase i
    have sub : B ⊆ A := erase_subset i A
    have gone : i ∉ B := notMem_erase _ _
    have rest : (∑ j ∈ B, p j) < 1 := by
      unfold B
      linarith only [pos i, add_sum_erase A p hi, small]
    obtain ⟨U,hu,cost⟩ := ih B (erase_ssubset hi)
      (fun j hj k hk => bound j (sub hj) k (sub hk)) rest
    have prev : ∑ j ∈ B, ((U j).card:ℝ) = N*(∑ j ∈ B, p j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨t,e⟩ := hu j hj
      rw [e,shift_size,mass]
    have used (j) (hj : j ∈ B) :
        ((V i).card:ℝ)^2*(U j).card ≤
        (∑ t, ((hit (V i) (U j) t).card:ℝ)^2) + N^3 * p i * d i j := by
      obtain ⟨t,e⟩ := hu j hj
      rw [e,shift_size,adjust599]
      exact bound i hi j (sub hj) (Ne.symm (mem_erase.mp hj).1)
    have charges := sum_le_sum used
    rw [← mul_sum,prev,mass,sum_add_distrib,← mul_sum] at charges
    have sameCost : (∑ j ∈ B, d i j) = ∑ j ∈ A, d i j := by
      simpa only [diag, zero_add] using add_sum_erase A (d i) hi
    rw [sameCost] at charges
    obtain ⟨t,main⟩ := greedy592 (V i) B U _ _ _ (mass i) prev hn
    have paid : (∑ x ∈ shift (V i) (-t), (loadAt B U x:ℝ)) ≤
        N * (f609 (∑ j ∈ A, p j)*debt610 A d - f609 (∑ j ∈ B, p j)*debt610 B d) := by
      rw [← Nat.cast_sum,insert599,Nat.cast_sum]
      have pi := pos i
      apply le_of_mul_le_mul_left _ (show 0 < N^2*p i*(1-∑ j ∈ B, p j) from
        mul_pos (by positivity) (sub_pos.mpr rest))
      change (∑ j ∈ A, d i j) ≤ (1-(∑ j ∈ B, p j)) *
        (f609 (∑ j ∈ A, p j)*debt610 A d - f609 (∑ j ∈ B, p j)*debt610 B d) at last
      linarith only [main,charges,mul_le_mul_of_nonneg_left last
        (show 0 ≤ N^3*p i by positivity)]
    let W := Function.update U i (shift (V i) (-t))
    have hw : W i = shift (V i) (-t) := by simp [W]
    have away (j) (hj : j ∈ B) : W j = U j := by simp [W, (mem_erase.mp hj).1]
    have same : loadAt B W = loadAt B U := by
      funext x
      unfold loadAt
      rw [filter_congr (fun j hj => show x ∈ W j ↔ x ∈ U j by rw [away j hj])]
    refine ⟨W,?_,?_⟩
    · intro j hj
      by_cases ne : j = i
      · subst j; exact ⟨-t,hw⟩
      have m := mem_erase.mpr ⟨ne,hj⟩
      rw [away j m]
      exact hu j m
    have hp : pairsAt B W = pairsAt B U := by unfold pairsAt; rw [same]
    have new := grow B W i gone
    rw [show insert i B = A from insert_erase hi, hw,hp,same] at new
    rw [new, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    linarith only [cost,paid]
end Gap

namespace Gap

set_option maxHeartbeats 800000 in
theorem rate803 (s D : ℝ) (near : |s-37/50| ≤ 67/500)
    (pay : D ≤ 251/2000+17/50*(s-37/50)-9/5*(s-37/50)^2) :
    f609 s*D ≤ 47/150-2*(1-s)/3 := by
  rw [abs_le] at near
  have hp := pos609 s (by linarith)
  have h : 0 < 1-s := by linarith
  have g : 0 ≤ g609 s := by
    unfold g609
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    unfold den609
    nlinarith [sq_nonneg (1-s)]
  apply (mul_le_mul_of_nonneg_left pay (div_nonneg g h.le : 0 ≤ f609 s)).trans
  have bd : 0 ≤ (47/150-2*(1-s)/3)*(1-s)*12*den609 s -
      (6*den609 s-s*(2-s))*(251/2000+17/50*(s-37/50)-9/5*(s-37/50)^2) := by
    unfold den609
    rcases le_total s (37/50) with lo|hi
    · let x := s-303/500
      let y := 37/50-s
      have xp : 0 ≤ x := by unfold x;linarith
      have yp : 0 ≤ y := by unfold y;linarith
      have z : 0 ≤ 29137698884/503778025*y^4+8647430904/100755605*x*y^3+
          653635871/20151121*x^2*y^2+52974500/20151121*x^3*y+10873500/20151121*x^4 := by
        positivity
      unfold x y at z
      linarith only [z]
    · let x := s-37/50
      let y := 437/500-s
      have xp : 0 ≤ x := by unfold x;linarith
      have yp : 0 ≤ y := by unfold y;linarith
      have z : 0 ≤ 10873500/20151121*y^4+34013500/20151121*x*y^3+
          596752871/20151121*x^2*y^2+2986576516/100755605*x^3*y+1781476944/503778025*x^4 := by
        positivity
      unfold x y at z
      linarith only [z]
  unfold g609
  field_simp
  linarith only [bd]
end Gap

open Finset
namespace Gap
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
theorem select805 (C w : I → I → ℝ) (p : I → ℝ) (e : ℝ)
    (diag : ∀ i, w i i=0) (wn : ∀ i j, 0 ≤ w i j)
    (sym : ∀ i j, C i j=C j i) (cn : ∀ i j, 0 ≤ C i j) (cp : ∀ i j, C i j ≤ p i)
    (wp : ∀ i j, w i j * p i * p j = p i*p j-C i j*p j)
    (pos : ∀ i, 0 < p i) (full : ∑ i,p i=1)
    (small : (∑ i,p i^2) ≤ 73/1000) (he : e ≤ 1) (sz : 37/50 ≤ e)
    (enough : (1-e)*(37/50)^2 + (9/20)*((∑ i,p i^2)/(37/50)^2)^2 ≤ 251/2000)
    (rich : e*(∑ i,p i)*(∑ i,p i^2) ≤ ∑ i, ∑ j, p i*p j*C i j) :
    ∃ B : Finset I, |(∑ i ∈ B,p i)-37/50| ≤ 67/500 ∧
      f609 (∑ i ∈ B,p i)*debt610 B (fun i j => p i*p j-C i j*p j) ≤
        47/150-2*(1-(∑ i ∈ B,p i))/3 := by
  let s : ℝ := 37/50
  have hs : 0 < s := by unfold s;norm_num
  have sz : s ≤ e*(∑ i,p i) := by simpa only [full,mul_one] using sz
  have non : 0 ≤ ∑ i,p i := sum_nonneg fun i _ => (pos i).le
  have en : 0 ≤ e := nonneg_of_mul_nonneg_left (hs.le.trans sz)
    (hs.trans_le (sz.trans (mul_le_of_le_one_left non he)))
  obtain ⟨t,x,ht,massx,bx,cl⟩ := mass799 p s pos hs (sz.trans (mul_le_of_le_one_left non he))
  have cost := save797 C w p x t sym cn cp wp ht bx cl
  have gap : 0 ≤ ∑ i,p i*(t*p i-x i^2) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (pos i).le
    apply sub_nonneg.mpr
    rcases cl i with hi|⟨hi,q⟩
    · exact hi.le
    · simpa [hi] using q
  have idn : (∑ i,p i*(t*p i-x i^2)) = t*(∑ i,p i^2) - ∑ i,p i*x i^2 := by
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have loss := mul_le_mul_of_nonneg_right sz gap
  rw [idn] at loss cost
  have v := spread800 p x pos
  rw [massx] at v cost
  have ok : quad670 w (fun i => p i*x i) ≤ (1-e)*s^2 := by
    linarith only [cost,loss,mul_le_mul_of_nonneg_left rich ht.le,mul_le_mul_of_nonneg_left v en]
  have box (i) : 0 ≤ p i*x i ∧ p i*x i ≤ p i :=
    ⟨mul_nonneg (pos i).le (bx i).1,mul_le_of_le_one_right (pos i).le (bx i).2⟩
  let h := (∑ i,p i^2)/s^2
  have hn : 0 ≤ h := by unfold h;positivity
  have htop : h ≤ 67/500 := by unfold h;apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr;unfold s;linarith only [small]
  have vs := spread800 p x pos
  rw [massx,full,one_mul] at vs
  have tg : s^2 ≤ t*(∑ i,p i^2) := by linarith only [vs,gap,idn]
  have high (i : I) (_ : 0 < p i*x i) (u : p i*x i < p i) : p i ≤ h := by
    have xi := lt_of_mul_lt_mul_left (show p i*x i < p i*1 by simpa using u) (pos i).le
    have tx : t*p i ≤ 1 := by
      rcases cl i with a|⟨a,_⟩
      · rw [← a];nlinarith [(bx i).1]
      · linarith
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    have nz : 0 ≤ ∑ j,p j^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left tg (pos i).le,mul_le_mul_of_nonneg_right tx nz]
  obtain ⟨y,edge,mass,bd⟩ := round802 w p _ diag wn box h (9/5) (17/50) hn high (by norm_num)
  let B := univ.filter (fun i => y i=p i)
  have f (i) : y i = if y i=p i then p i else 0 := by
    split
    · assumption
    · exact (edge i).resolve_right (by assumption)
  have total : (∑ i ∈ B, p i) = ∑ i, y i := by
    unfold B
    rw [sum_filter]
    exact sum_congr rfl fun i _ => (f i).symm
  have q : debt610 B (fun i j => p i*p j-C i j*p j) = quad670 w y := by
    unfold B debt610 quad670
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [sum_filter]
    by_cases h : y i=p i
    · rw [if_pos h]
      apply sum_congr rfl
      intro j _
      conv_rhs => rw [h,f j]
      split_ifs <;> simp [wp]
    · rw [if_neg h,f i,if_neg h]
      simp
  rw [massx] at mass bd
  have near : |(∑ i ∈ B,p i)-37/50| ≤ 67/500 := by rw [total];exact mass.trans htop
  refine ⟨B,near,rate803 _ _ near ?_⟩
  rw [q,total]
  change (1-e)*s^2 + 9/20*h^2 ≤ _ at enough
  unfold s at ok bd enough
  linarith only [ok,bd,enough]
end Gap

open Finset
namespace Gap

theorem end807 (y C : ℝ) (hy : 0 ≤ y) 
    (small : C ≤ 47/150-2*y/3) :
    -(1-y)^2+2*C+(1+2*y+y^3/2+C*(1-y+y^2/2))/den593 y < 1 := by
  have dy : 0 < den593 y := by unfold den593; positivity
  have gain : 0 ≤ 2*den593 y+(1-y+y^2/2) := by unfold den593; nlinarith
  have pay := mul_le_mul_of_nonneg_right small gain
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ dy]
  unfold den593 at pay ⊢
  have k : 0 < 3/50-47/150*y+59/300*y^2+y^3/2+y^4/2 := by
    linarith only [mul_nonneg (sq_nonneg (3/10-y)) hy,
      mul_nonneg (sq_nonneg (3/10-y)) (sq_nonneg y),sq_nonneg (3/10-y),sq_nonneg (31/100-y)]
  linarith only [pay,k]

theorem quad807 (y : ℝ) (hy : 0 ≤ y) (ub : y ≤ 2/5) (j : ℕ) :
    extra595 y j ≤ 2+y+y^2/2 - j*(1+y^2/2) +
      ((j:ℝ)*(j-1)/2)*(1-y+y^2/2) := by
  rcases j with _|_|_|j
  · simp [extra595]
  · simp [extra595]; linarith
  · norm_num [extra595]; linarith
  simp only [extra595, Nat.cast_succ]
  have low : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have two : 0 ≤ ((j:ℝ)+3)*((j:ℝ)+2)*(1-y+y^2/2-3/5) :=
    mul_nonneg (by positivity) (by nlinarith)
  have above := mul_le_mul_of_nonneg_left (show 1+y^2/2 ≤ 11/10 by nlinarith) (show (0:ℝ) ≤ (j:ℝ)+3 by positivity)
  linarith only [two,above,hy,sq_nonneg y,sq_nonneg (j:ℝ),low]

variable {G I : Type*} [AddCommGroup G] [Fintype G]

theorem start807 (f : G → ℕ) (N y C : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (hy : 0 ≤ y) (ub : y ≤ 2/5)
    (mass : ∑ x, (f x:ℝ) = N*(1-y))
    (pairs : ∑ x, ((f x:ℝ)*((f x:ℝ)-1)/2) = N*C)
    (small : C ≤ 47/150-2*y/3) :
    ∑ x, price595 y (f x) < N := by
  have np : 0 < N := by rw [← hn]; positivity
  have dy : 0 < den593 y := by unfold den593; positivity
  have bd (x : G) (_ : x ∈ univ) :
      price595 y (f x) * den593 y ≤
        (y^2+y-2)*den593 y+(2+y+y^2/2) +
        (f x:ℝ)*((1+2*y)*den593 y-(1+y^2/2)) +
        ((f x:ℝ)*((f x:ℝ)-1)/2)*(2*den593 y+(1-y+y^2/2)) := by
    unfold price595
    rw [add_mul, div_mul_cancel₀ _ dy.ne']
    linarith only [quad807 y hy ub (f x)]
  have total := sum_le_sum bd
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hn,
    ← sum_mul, mass, ← sum_mul, pairs] at total
  have good := end807 y C hy small
  have r := mul_lt_mul_of_pos_right good dy
  rw [add_mul, div_mul_cancel₀ _ dy.ne'] at r
  apply lt_of_mul_lt_mul_right _ dy.le
  linarith only [total,mul_lt_mul_of_pos_left r np]
variable [DecidableEq G] [DecidableEq I]
set_option maxHeartbeats 600000 in
theorem average807 [Fintype I] (B : Finset I) (V : I → Finset G) (p : I → ℝ)
    (N : ℝ) (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i) (full : ∑ i, p i = 1)
    (d : I → I → ℝ) (nn : ∀ i j, 0 ≤ d i j) (diag : ∀ i, d i i = 0)
    (bound : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      ((V i).card:ℝ)^2*(V j).card ≤
        (∑ t, ((hit (V i) (V j) t).card:ℝ)^2) + N^3 * p i * d i j)
    (cover : 3/5 ≤ ∑ i ∈ B, p i) (cap : ∑ i ∈ B, p i < 1)
    (test : f609 (∑ i ∈ B, p i)*debt610 B d ≤ 47/150-2*(1-∑ i ∈ B, p i)/3) :
    ∃ t : I → G, (∑ x, price595 0 (∑ i, if x+t i ∈ V i then 1 else 0)) < N := by
  have np : 0 < N := by rw [← hn]; positivity
  obtain ⟨U,hu,cost⟩ := pack612 B V p N hn pos mass d nn diag bound cap
  have paid := cost.trans (mul_le_mul_of_nonneg_left test (show 0 ≤ 2*N by positivity))
  let D := univ \ B
  let y := ∑ i ∈ D, p i
  have yy : (∑ i ∈ B, p i) = 1-y := by
    have eq : y + (∑ i ∈ B, p i) = ∑ i, p i := sum_sdiff (subset_univ B)
    change y + (∑ i ∈ B, p i) = _ at eq
    linarith
  rw [yy, sub_sub_cancel] at paid
  have sy : y ≤ 2/5 := by linarith
  have py : 0 ≤ y := sum_nonneg fun i _ => (pos i).le
  have total : ∑ x, (loadAt B U x:ℝ) = N*(1-y) := by
    rw [← Nat.cast_sum, atotal, Nat.cast_sum, ← yy, mul_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨d,h⟩ := hu i hi
    rw [h,shift_size,mass]
  let C := (pairsAt B U:ℝ)/(2*N)
  have pay : C ≤ 47/150-2*y/3 := by
    unfold C
    rw [div_le_iff₀ (by positivity : 0 < 2*N), mul_comm]
    exact paid
  have cp : ∑ x, ((loadAt B U x:ℝ)*((loadAt B U x:ℝ)-1)/2) = N*C := by
    unfold C
    simp only [div_eq_mul_inv, ← sum_mul, ← convert601]
    field_simp
  have start := start807 _ _ _ _ hn py sy total cp pay
  obtain ⟨t,ht⟩ := finish596 D V p (loadAt B U) N hn (fun i => (pos i).le) mass
  have chosen (i) : ∃ d : G, i ∈ B → U i = shift (V i) d := by
    by_cases h : i ∈ B
    · obtain ⟨d,e⟩ := hu i h
      exact ⟨d,fun _ => e⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  choose v hv using chosen
  let u := fun i => if i ∈ B then v i else t i
  have eq (x : G) : (∑ i, if x+u i ∈ V i then 1 else 0) =
      loadAt B U x + ∑ i ∈ D, if x+t i ∈ V i then 1 else 0 := by
    rw [← sum_sdiff (subset_univ B), add_comm, loadAt, card_filter]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp only [u,if_pos hi,hv i hi,shift_mem]
    · apply sum_congr rfl
      intro i hi
      simp only [u,if_neg (mem_sdiff.mp hi).2]
  refine ⟨u, ?_⟩
  simp_rw [eq]
  exact ht.trans_lt start
end Gap

open Finset
namespace Gap
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 600000 in
theorem rich808 (V : I → Finset G) (p : I → ℝ) (N : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i) (full : ∑ i, p i = 1)
    (C : I → I → ℝ) (sym : ∀ i j, C i j=C j i) (diag : ∀ i, C i i=p i)
    (cn : ∀ i j, 0 ≤ C i j) (cup : ∀ i j, C i j ≤ p i)
    (hitcost : ∀ i j, i ≠ j → N^3 * p i * p j * C i j ≤
      ∑ v, ((hit (V i) (V j) v).card:ℝ)^2)
    (S : ℝ) (sq : (∑ i,p i^2)=S) (small : S ≤ 73/1000)
    (rich : (771/1000+11/4*S^2)*S ≤ ∑ i, ∑ j,p i*p j*C i j) :
    ∃ v : I → G, (∑ x, price595 0 (∑ i, if x+v i ∈ V i then 1 else 0)) < N := by
  let w := fun i j => (p i-C i j)/p i
  have wd (i) : w i i=0 := by simp [w,diag]
  have wn (i j) : 0 ≤ w i j := div_nonneg (sub_nonneg.mpr (cup i j)) (pos i).le
  have wp (i j) : w i j * p i * p j = p i*p j-C i j*p j := by
    unfold w
    rw [div_mul_cancel₀ _ (pos i).ne',sub_mul]
  have sn : 0 ≤ S := sq ▸ sum_nonneg fun _ _ => sq_nonneg _
  have bound : S^2 ≤ (73/1000:ℝ)^2 := by nlinarith
  obtain ⟨B,hb,cost⟩ := select805 C w p (771/1000+11/4*S^2) wd wn sym cn cup wp pos full
    (by rwa [sq]) (by linarith only [bound]) (by nlinarith only [sq_nonneg S])
    (by rw [sq];norm_num;linarith only [sq_nonneg S])
    (by simpa only [full,sq,mul_one] using rich)
  rw [abs_le] at hb
  refine average807 B V p N hn pos mass full (fun i j => p i*p j-C i j*p j)
    (fun i j => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (cup i j) (pos j).le))
    (by intro i; simp [diag]) ?_ (by linarith) (by linarith) cost
  intro i _ j _ ne
  rw [mass,mass]
  linarith only [hitcost i j ne]
end Gap

open Finset
namespace Gap
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 600000 in
theorem fork942 (V : I → Finset G) (p : I → ℝ) (N : ℝ)
    (hn : (Fintype.card G:ℝ) = N) (pos : ∀ i, 0 < p i)
    (mass : ∀ i, ((V i).card:ℝ) = N*p i) (full : ∑ i, p i = 1)
    (C : I → I → ℝ) (sym : ∀ i j, C i j=C j i) (diag : ∀ i, C i i=p i)
    (cn : ∀ i j, 0 ≤ C i j) (cup : ∀ i j, C i j ≤ p i)
    (hitcost : ∀ i j, i ≠ j → N^3 * p i * p j * C i j ≤
      ∑ v, ((hit (V i) (V j) v).card:ℝ)^2)
    (S : ℝ) (sq : (∑ i,p i^2)=S) :
    31189 ≤ 427258*S ∨
    394403936 * (∑ i, ∑ j,p i*p j*C i j) ≤ 310001494*S ∨
    ∃ v : I → G, (∑ x, price595 0 (∑ i, if x+v i ∈ V i then 1 else 0)) < N := by
  by_cases large : 31189 ≤ 427258*S
  · exact .inl large
  right
  by_cases low : 394403936 * (∑ i, ∑ j,p i*p j*C i j) ≤ 310001494*S
  · exact .inl low
  right
  have sn : 0 ≤ S := sq ▸ sum_nonneg fun _ _ => sq_nonneg _
  have small : S ≤ 73/1000 := by linarith
  refine rich808 V p N hn pos mass full C sym diag cn cup hitcost S sq small ?_
  have h : (771/1000+11/4*S^2) ≤ (393/500:ℝ) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h sn, low, sn]
end Gap

open Finset
namespace Gap
def beta944 (j : ℕ) := if j ≤ 1 then 0 else if j = 2 then 3 else j*j-2
def wt944 (j : ℕ) := if j ≤ 1 then 0 else 4*j-2+(if 6 ≤ j then 1 else 0)+(if 10 ≤ j then 1 else 0)
def tri944 (j : ℕ) := if j ≤ 2 then 0 else if j < 6 then 21*(j-1) else 18*j

lemma price944 (j : ℕ) : price595 0 j = (beta944 j : ℝ) := by
  match j with
  | 0 | 1 | 2 => norm_num [price595,den593,extra595,beta944]
  | k+3 =>
    have h : 2 ≤ (k+3)*(k+3) := by nlinarith
    simp [price595,den593,extra595,beta944,Nat.cast_sub h]
    ring

set_option maxHeartbeats 600000 in
lemma charges944 (j : ℕ) :
    let b := if 3 ≤ j then j else 0
    let p := if j = 2 then 1 else 0
    let t := if 4 ≤ j ∧ j ≤ 9 then 1 else 0
    let u := if j = 5 ∨ j = 8 ∨ j = 9 then 1 else 0
    let w := wt944 j
    let q := beta944 j
    3*(b+2*p) ≤ 2*q ∧ 2*(b+p) ≤ q ∧ 250*w ≤ 500*q+17*p ∧
    50*b+56*p+100*w+50*u ≤ 225*q ∧ 10*b+11*p+10*w+10*t ≤ 25*q ∧
    2*b+2*p+3*w+t+2*u ≤ 7*q ∧ tri944 j ≤ 6*q := by
  by_cases h : j ≤ 9
  · have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have big : 10*j ≤ j*j := Nat.mul_le_mul_right _ (by omega)
  simp [wt944,beta944,tri944,show ¬j ≤ 2 by omega,show 3 ≤ j by omega,show 4 ≤ j by omega,
    show 6 ≤ j by omega,show 10 ≤ j by omega,show ¬j < 6 by omega,show ¬j ≤ 1 by omega,
    show j ≠ 2 by omega,show j ≠ 5 by omega,show j ≠ 8 by omega,show j ≠ 9 by omega,h]
  omega

lemma large944 (t j : ℕ) (ht : 4 ≤ t) (hj : t ≤ j) :
    t*j-(if j=t then 2 else 0) ≤ beta944 j := by
  by_cases e : j=t
  · subst t; simp [beta944,show ¬j ≤ 1 by omega,show j ≠ 2 by omega]
  have h := Nat.mul_le_mul_right j (show t+1 ≤ j by omega)
  rw [Nat.add_mul,one_mul] at h
  simp only [beta944, if_neg (show ¬j ≤ 1 by omega), if_neg (show j ≠ 2 by omega), if_neg e]
  omega
end Gap

open Finset
namespace Gap
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

def placed (V : I → Finset G) (A : Finset I) (v : I → G) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (shift (V i) (v i)) (shift (V j) (v j))

omit [Fintype G] [DecidableEq I] in
lemma used_size (V : I → Finset G) (A : Finset I) (v : I → G) (ok : placed V A v) :
    (A.biUnion fun i => shift (V i) (v i)).card = ∑ i ∈ A, (V i).card := by
  rw [card_biUnion (show Set.PairwiseDisjoint (A : Set I) (fun i => shift (V i) (v i))
      from fun _ hi _ hj neq => ok _ hi _ hj neq)]
  simp

theorem extend_small (V : I → Finset G) (A B : Finset I)
    (small : ∀ i ∈ B, (V i).card ≤ 1) (total : ∑ i ∈ A ∪ B, (V i).card ≤ Fintype.card G)
    (p : ∃ v, placed V A v) : ∃ v, placed V (A ∪ B) v := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert i B hi ih =>
    rw [union_insert] at total ⊢
    obtain ⟨v,hv⟩ := ih (fun j hj => small j (mem_insert_of_mem hj))
      ((sum_le_sum_of_subset (subset_insert i _)).trans total)
    by_cases mem : i ∈ A ∪ B
    · rw [insert_eq_of_mem mem]; exact ⟨v,hv⟩
    let W := (A ∪ B).biUnion fun j => shift (V j) (v j)
    have sum : (V i).card + W.card ≤ Fintype.card G := by
      rw [sum_insert mem] at total
      simpa only [W,used_size V _ v hv] using total
    obtain ⟨d,hd⟩ : ∃ d : G, Disjoint (shift (V i) d) W := by
      by_cases z : V i = ∅
      · exact ⟨0,by simp [z,shift]⟩
      obtain ⟨x,hx⟩ := card_eq_one.mp
        (le_antisymm (small i (mem_insert_self _ _)) (card_pos.mpr (nonempty_iff_ne_empty.mpr z)))
      obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
        (show W.card < (univ : Finset G).card by rw [hx,card_singleton] at sum; rw [card_univ]; omega)
      exact ⟨x-y,by simpa [shift,hx] using hy⟩
    have away (j) (hj : j ∈ A ∪ B) : Disjoint (shift (V i) d) (shift (V j) (v j)) :=
      hd.mono_right (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩)
    refine ⟨Function.update v i d,?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a
    · have b := (mem_insert.mp hy).resolve_left ne.symm
      simpa only [Function.update_self,Function.update_of_ne ne.symm] using
        (show Disjoint (shift (V x) d) (shift (V y) (v y)) from away y b)
    have u : x ≠ i := fun e => mem (e ▸ a)
    rcases mem_insert.mp hy with rfl|b
    · simpa only [Function.update_self,Function.update_of_ne u] using (away x a).symm
    have t : y ≠ i := fun e => mem (e ▸ b)
    simpa only [Function.update_of_ne u,Function.update_of_ne t] using hv x a y b ne

end Gap
namespace OMA.S_mo_271115
open Gap
variable {n : ℕ} [NeZero n]

def supportAt (S : Finset (Cell n)) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun r => (r,j) ∈ S

omit [NeZero n] in
lemma support_sum (S : Finset (Cell n)) :
    ∑ j, (supportAt S j).card = S.card := by
  simp only [supportAt, card_filter]
  rw [sum_comm, ← Fintype.sum_prod_type']
  simp

omit [NeZero n] in
lemma transversal_from_inj (S : Finset (Cell n)) (sz : S.card = n)
    (v h : Shifts n) (inj : Set.InjOn
      (fun p => (shiftRows h (shiftColumns v p)).2) S) :
    ∀ j : Fin n, ∃! p : Cell n, p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j := by
  let f (p : Cell n) := (shiftRows h (shiftColumns v p)).2
  have full : S.image f = univ := eq_univ_of_card (S.image f) (by
    change Set.InjOn f (↑S) at inj
    rw [card_image_iff.mpr inj,sz,Fintype.card_fin])
  intro j
  obtain ⟨p,hp,e⟩ := mem_image.mp (show j ∈ S.image f from full.symm ▸ mem_univ j)
  exact ⟨p, ⟨hp,e⟩,fun q hq => inj hq.1 hp (hq.2.trans e.symm)⟩

def across (v : Shifts n) (p : Cell n) : Cell n := (p.2, p.1 + v p.2)
def rowView (S : Finset (Cell n)) (v : Shifts n) := supportAt (S.image (across v))

omit [NeZero n] in
lemma across_inj (v : Shifts n) : Function.Injective (across v) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨rfl,e⟩ := Prod.mk.inj (show (i,x+v i) = (j,y+v j) from h)
  rw [add_right_cancel e]

theorem complete_rows (S : Finset (Cell n)) (sz : S.card = n) (v : Shifts n)
    (A : Finset (Fin n)) (small : ∀ i ∉ A, (rowView S v i).card ≤ 1)
    (pack : ∃ w, placed (rowView S v) A w) :
    ∃ h : Shifts n, ∀ j : Fin n,
      ∃! p : Cell n, p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j := by
  have full : A ∪ (univ \ A) = univ := by ext; simp
  have p := extend_small (rowView S v) A (univ \ A)
    (fun i hi => small i (mem_sdiff.mp hi).2) (by
      rw [full,rowView,support_sum,card_image_of_injective _ (across_inj v),sz,Fintype.card_fin]) pack
  rw [full] at p
  obtain ⟨w,ok⟩ := p
  refine ⟨fun i => -w i,transversal_from_inj S sz v _ ?_⟩
  let r (x : Cell n) := x.1 + v x.2
  have pos (x : Cell n) (hx : x ∈ S) :
      x.2 - w (r x) ∈ shift (rowView S v (r x)) (w (r x)) := by
    exact mem_image.mpr ⟨x.2,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  intro x hx y hy e
  change x.2 + -w (r x) = y.2 + -w (r y) at e
  simp only [← sub_eq_add_neg] at e
  by_cases eq : r x = r y
  · rw [eq] at e
    simp only [sub_eq_add_neg] at e
    exact across_inj v (Prod.ext (add_right_cancel e) eq)
  exact (disjoint_left.mp (ok _ (mem_univ _) _ (mem_univ _) eq) (pos x hx)
    (e.symm ▸ pos y hy)).elim

end OMA.S_mo_271115

open Finset
namespace Gap

def big953 (j : ℕ) := if 3 ≤ j then j else 0
def pair953 (j : ℕ) := if j = 2 then 1 else 0
def middle953 (j : ℕ) := if 4 ≤ j ∧ j ≤ 9 then 1 else 0
def extra953 (j : ℕ) := if j = 5 ∨ j = 8 ∨ j = 9 then 1 else 0
def stage953 (k j : ℕ) := if k ≤ j then k*j-(if j=k then 2 else 0) else 0

def budget953 {n : ℕ} (f : Fin n → ℕ) : Prop :=
  let B := ∑ x, big953 (f x)
  let p := ∑ x, pair953 (f x)
  let U := ∑ x, extra953 (f x)
  let T := ∑ x, middle953 (f x)
  let w := ∑ x, wt944 (f x)
  3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
  50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
  2*B+2*p+3*w+T+2*U < 7*n ∧ (∑ x, tri944 (f x)) < 6*n ∧
  ∀ k ≥ 4, (∑ x, stage953 k (f x)) < n

theorem beta953 {n : ℕ} (f : Fin n → ℕ) (h : (∑ x, price595 0 (f x)) < (n:ℝ)) :
    budget953 f := by
  simp only [price944, ← Nat.cast_sum, Nat.cast_lt] at h
  have a := fun x => charges944 (f x)
  unfold budget953
  dsimp only [big953,pair953,extra953,middle953]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum] at t
    omega
  · have t := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.2
    simp only [← mul_sum] at t
    omega
  · intro k hk
    refine lt_of_le_of_lt (sum_le_sum fun x _ => ?_) h
    unfold stage953
    split
    · exact large944 _ _ hk ‹_›
    · exact Nat.zero_le _

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def share954 (V : I → Finset (Fin n)) (i : I) := ((V i).card:ℝ)/n
noncomputable def corr954 (V : I → Finset (Fin n)) (i j : I) : ℝ :=
  if i=j then share954 V i else
    (∑ d, ((hit (V i) (V j) d).card:ℝ)^2) / ((n:ℝ)^3 * share954 V i * share954 V j)

lemma upper954 (A B : Finset (Fin n)) :
    (∑ d, ((hit A B d).card:ℝ)^2) ≤ A.card * ((A.card:ℝ) * B.card) := by
  have eq : ∑ d, (hit A B d).card = A.card*B.card := by
    simpa [mul_comm] using (anchor_count A B fun _ => 1).symm
  have b : ∑ d, ((hit A B d).card:ℝ) = (A.card:ℝ)*B.card := by exact_mod_cast eq
  rw [← b,mul_sum]
  exact sum_le_sum fun d _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hit_le A B d) (by positivity)

theorem selectors954 (V : I → Finset (Fin n)) (occ : ∀ i, 0 < (V i).card)
    (total : ∑ i, (V i).card = n) :
    31189 ≤ 427258*(∑ i,share954 V i^2) ∨
    394403936 * (∑ i, ∑ j,share954 V i*share954 V j*corr954 V i j) ≤ 310001494*(∑ i,share954 V i^2) ∨
    ∃ v : I → Fin n, (∑ x, price595 0 (∑ i, if x+v i ∈ V i then 1 else 0)) < (n:ℝ) := by
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have pos (i : I) : 0 < share954 V i := div_pos (by exact_mod_cast occ i) nn
  have mass (i : I) : ((V i).card:ℝ) = (n:ℝ)*share954 V i := by
    unfold share954
    field_simp
  have full : ∑ i, share954 V i = 1 := by
    apply mul_left_cancel₀ nn.ne'
    simp only [mul_sum,← mass,← Nat.cast_sum,total,mul_one]
  refine fork942 V (share954 V) n (by simp) pos mass full (corr954 V) ?_ ?_ ?_ ?_ ?_ _ rfl
  · intro i j
    by_cases h : i=j
    · rw [h]
    have eq := corr429 (V i) (V j) 0
    have eq' := corr429 (V j) (V i) 0
    simp only [add_zero,← sq] at eq eq'
    have hsum : ∑ d, ((hit (V i) (V j) d).card:ℝ)^2 =
        ∑ d, ((hit (V j) (V i) d).card:ℝ)^2 := by
      norm_cast
      rw [eq,eq']
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp only [corr954,if_neg h,if_neg (Ne.symm h),hsum]
    rw [mul_right_comm _ (share954 V i)]
  · intro i; simp [corr954]
  · intro i j
    unfold corr954
    split
    · exact (pos i).le
    · have := pos i; have := pos j; positivity
  · intro i j
    unfold corr954
    split
    · exact le_rfl
    · have pi := pos i
      have pj := pos j
      apply (div_le_iff₀ (by positivity)).mpr
      refine (upper954 (V i) (V j)).trans ?_
      rw [mass,mass]
      exact le_of_eq (by ring)
  · intro i j h
    have pi := pos i
    have pj := pos j
    unfold corr954
    rw [if_neg h,mul_div_cancel₀ _ (by positivity)]
end Gap

open Finset
namespace Gap

def sparse955 {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (V : I → Finset (Fin n)) : Prop :=
  31189 ≤ 427258*(∑ i,share954 V i^2) ∨
  394403936 * (∑ i, ∑ j,share954 V i*share954 V j*corr954 V i j) ≤ 310001494*(∑ i,share954 V i^2)

def vertical955 (n : ℕ) [NeZero n] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (V : I → Finset (Fin n)),
    (∀ i, 0 < (V i).card) → (∑ i, (V i).card) = n → sparse955 V →
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0)

end Gap
namespace OMA.S_mo_271115
open Gap
variable {n : ℕ} [NeZero n]

theorem loads955 (S : Finset (Cell n)) (v : Shifts n) (x : Fin n) :
    (rowView S (fun j => -v j) x).card =
      ∑ j, if x+v j ∈ supportAt S j then 1 else 0 := by
  have eq : rowView S (fun j => -v j) x = univ.filter (fun j => x+v j ∈ supportAt S j) := by
    ext j
    simp only [rowView,supportAt,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨y,k⟩,h,e⟩
      change (k,y + -v k) = (j,x) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simpa [add_assoc] using h
    · intro h
      exact ⟨(x+v j,j),h,by simp [across]⟩
  rw [eq,card_filter]

end OMA.S_mo_271115
open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

lemma large1176 (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ 97/200) :
    y * price595 y 0+(1-y)*price595 y 1 < 1 := by
  have pos : 0 < den593 y := by unfold den593;positivity
  have u : y^3 ≤ (97/200:ℝ)^3 := pow_le_pow_left₀ lo hi 3
  have a : y^3*(1-y) ≤ (97/200:ℝ)^3*(1-97/200) := by
    have e : y^2 ≤ (97/200:ℝ)^2 := pow_le_pow_left₀ lo hi 2
    have p : 0 ≤ (97/200:ℝ)-y := by linarith
    have q : 0 ≤ (1-97/200:ℝ)*(y^2+97/200*y+(97/200)^2)-y^3 := by nlinarith
    nlinarith [mul_nonneg p q]
  have z : (y * price595 y 0+(1-y)*price595 y 1-1)*den593 y =
      -1+2*y+y^3*(1-y)/2 := by
    simp only [price595,extra595,Nat.cast_zero,Nat.cast_one]
    field_simp
    unfold den593
    ring
  exact sub_neg.mp (neg_of_mul_neg_left (by rw [z];linarith) pos.le)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem heavy1177 (V : I → Finset (Fin n)) (total : ∑ i, (V i).card = n)
    (j : I) (big : 103/200 ≤ share954 V j) :
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0) := by
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have pos (i : I) : 0 ≤ share954 V i := div_nonneg (by positivity) nn.le
  have mass (i : I) : ((V i).card:ℝ) = (n:ℝ)*share954 V i := by
    unfold share954
    field_simp
  have full : ∑ i, share954 V i = 1 := by
    apply mul_left_cancel₀ nn.ne'
    simp only [mul_sum,← mass,← Nat.cast_sum,total,mul_one]
  let A := univ.erase j
  let y := ∑ i ∈ A, share954 V i
  have eq : share954 V j+y=1 := (add_sum_erase univ _ (mem_univ j)).trans full
  have good := large1176 y (sum_nonneg (fun i _ => pos i)) (by linarith)
  let f := fun x => if x ∈ V j then 1 else 0
  obtain ⟨v,h⟩ := finish596 A V (share954 V) f n (by simp) pos mass
  have price : (∑ x, price595 y (f x)) < (n:ℝ) := by
    have piece (x : Fin n) : price595 y (f x)=price595 y 0+
        (if x ∈ V j then price595 y 1-price595 y 0 else 0) := by
      unfold f;split <;> ring
    rw [sum_congr rfl (fun x _ => piece x),sum_add_distrib,← sum_filter,
      show univ.filter (· ∈ V j)=V j by ext;simp,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul,mass j,show share954 V j=1-y by linarith]
    linarith [mul_lt_mul_of_pos_left good nn]
  let u := Function.update v j 0
  refine ⟨u,beta953 _ ?_⟩
  apply lt_of_eq_of_lt _ (h.trans_lt price)
  apply sum_congr rfl
  intro x _
  congr 1
  rw [← add_sum_erase univ _ (mem_univ j)]
  apply congrArg₂ (· + ·)
  · simp [f,u]
  apply sum_congr rfl
  intro i m
  rw [show u i=v i from Function.update_of_ne (mem_erase.mp m).1 _ _]
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n]

def remaining1178 (n : ℕ) [NeZero n] : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (V : I → Finset (Fin n)),
    (∀ i, 0 < (V i).card) → (∑ i, (V i).card) = n → sparse955 V →
    (∀ i, share954 V i < 103/200) →
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0)

lemma finish1178 (h : remaining1178 n) : vertical955 n := by
  intro I _ _ V pos total low
  by_cases b : ∀ i, share954 V i < 103/200
  · exact h I V pos total low b
  push Not at b
  obtain ⟨j,l⟩ := b
  exact heavy1177 V total j l
end Gap

namespace Gap

def trial482 : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => trial482 ps (fun n => (1-p)*f n + p*f (n+1))

theorem trialAdd482 (ps : List ℝ) (f g : ℕ → ℝ) (a : ℝ) :
    trial482 ps (fun n => f n + a*g n) = trial482 ps f + a*trial482 ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [trial482]
    rw [← ih]
    congr 1
    funext n
    ring

theorem trialMono482 (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (f g : ℕ → ℝ) (h : ∀ n, f n ≤ g n) : trial482 ps f ≤ trial482 ps g := by
  induction ps generalizing f g with
  | nil => exact h 0
  | cons p ps ih =>
    obtain ⟨le,ge⟩ := hp p (by simp)
    exact ih (fun q hq => hp q (by simp [hq])) _ _ fun n =>
      add_le_add (mul_le_mul_of_nonneg_left (h n) (sub_nonneg.mpr ge))
        (mul_le_mul_of_nonneg_left (h (n+1)) le)

def falling482 (k n : ℕ) : ℝ := n.descFactorial k

theorem increment482 (n k : ℕ) :
    falling482 (k+1) (n+1) = falling482 (k+1) n + (k+1:ℝ)*falling482 k n := by
  unfold falling482
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  by_cases h : k ≤ n
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    ring
  · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr (by omega : n < k)]
    simp

theorem moments482 (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p) (k : ℕ) :
    trial482 ps (falling482 k) ≤ ps.sum ^ k := by
  induction ps generalizing k with
  | nil =>
    cases k <;> simp [trial482,falling482]
  | cons p ps ih =>
    have h := hp p (by simp)
    have hh : ∀ q ∈ ps, 0 ≤ q := fun q hq => hp q (by simp [hq])
    have hn : 0 ≤ ps.sum := List.sum_nonneg hh
    cases k with
    | zero =>
      have eq : (fun n => (1-p)*falling482 0 n + p*falling482 0 (n+1)) = falling482 0 := by
        funext n
        simp [falling482]
      rw [trial482,eq,pow_zero]
      simpa using ih hh 0
    | succ k =>
      have eq : (fun n => (1-p)*falling482 (k+1) n + p*falling482 (k+1) (n+1)) =
          (fun n => falling482 (k+1) n + (p*(k+1:ℝ))*falling482 k n) := by
        funext n
        rw [increment482]
        ring
      rw [trial482,eq,trialAdd482,List.sum_cons,add_comm p]
      refine (add_le_add (ih hh (k+1)) (mul_le_mul_of_nonneg_left (ih hh k) (by positivity : 0 ≤ p*(k+1:ℝ)))).trans ?_
      have t := (Commute.all ps.sum p).pow_add_mul_le_add_pow hn (by positivity) (k+1)
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at t
      linarith

theorem tail482 (n : ℕ) :
    (if 10 < n then (n:ℝ)*((n:ℝ)+2) else 0) ≤ (143/39916800:ℝ)*falling482 11 n := by
  unfold falling482
  split
  next h =>
    have t := Nat.descFactorial_le 9 (show 9 ≤ n-2 by omega)
    rw [Nat.descFactorial_self] at t
    have q : 362880 * (n.descFactorial 2) ≤ n.descFactorial 11 := by
      rw [← Nat.descFactorial_mul_descFactorial (show 2 ≤ 11 by decide)]
      exact Nat.mul_le_mul_right _ t
    rw [Nat.descFactorial_succ,Nat.descFactorial_one] at q
    have a : (362880:ℝ)*(((n-1:ℕ):ℝ)*n) ≤ (n.descFactorial 11:ℝ) := by exact_mod_cast q
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at a
    have b : (11:ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  next => positivity

end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

abbrev Score1181 := ℕ → ℕ → ℝ

noncomputable def act1181 (p q : ℝ) (F : Score1181) : Score1181 := fun a b =>
  F a b + p*(F (a+1) b + F a (b+1) - 2*F a b) +
    p*q*(F (a+1) (b+1) - F (a+1) b - F a (b+1) + F a b)

noncomputable def eval1181 (p q : I → ℝ) : List I → Score1181 → ℝ
  | [], F => F 0 0
  | i::l, F => eval1181 p q l (act1181 (p i) (q i) F)

noncomputable def overlap1181 (S : Finset (Fin n)) (d : Fin n) : ℝ :=
  ((hit S S d).card:ℝ)/S.card

lemma step1181 (S : Finset (Fin n)) (pos : 0 < S.card) (x d : Fin n) (F : Score1181) (a b : ℕ) :
    (∑ u, F (a + if x+u ∈ S then 1 else 0) (b + if x+d+u ∈ S then 1 else 0)) =
    (n:ℝ)*act1181 ((S.card:ℝ)/n) (overlap1181 S d) F a b := by
  let L := F (a+1) b-F a b
  let R := F a (b+1)-F a b
  let W := F (a+1) (b+1)-F (a+1) b-F a (b+1)+F a b
  have point (u : Fin n) :
      F (a + if x+u ∈ S then 1 else 0) (b + if x+d+u ∈ S then 1 else 0) =
      F a b + (if x+u ∈ S then L else 0) + (if x+d+u ∈ S then R else 0) +
        (if x+u ∈ hit S S d then W else 0) := by
    simp only [hit,mem_filter,add_right_comm x u d,L,R,W]
    by_cases h : x+u ∈ S <;> by_cases k : x+d+u ∈ S <;> simp [h,k]
    ring
  have sum (y : Fin n) (T : Finset (Fin n)) (z : ℝ) :
      (∑ u, if y+u ∈ T then z else 0)=(T.card:ℝ)*z := by
    have e := Equiv.sum_comp (Equiv.addLeft y) (fun u => if u ∈ T then z else 0)
    refine e.trans ?_
    rw [← sum_filter,show univ.filter (· ∈ T)=T by ext;simp,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (fun u _ => point u)]
  simp only [sum_add_distrib,sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have sn : (0:ℝ)<S.card := by exact_mod_cast pos
  unfold L R W act1181 overlap1181
  field_simp
  ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [DecidableEq I]

def level1182 (V : I → Finset (Fin n)) (A : Finset I) (v : I → Fin n) (x : Fin n) :=
  ∑ i ∈ A, if x+v i ∈ V i then 1 else 0

noncomputable def pair1182 (l : Fin n → ℕ) (F : Fin n → Score1181) :=
  ∑ d, ∑ x, F d (l x) (l (x+d))

omit [NeZero n] in
lemma add1182 (V : I → Finset (Fin n)) (A : Finset I) (v : I → Fin n)
    (i : I) (m : i ∉ A) (u x : Fin n) :
    level1182 V (insert i A) (Function.update v i u) x =
      level1182 V A v x + if x+u ∈ V i then 1 else 0 := by
  unfold level1182
  rw [sum_insert m,Function.update_self,add_comm]
  congr 1
  exact sum_congr rfl fun j p => by rw [Function.update_of_ne (by rintro rfl;contradiction)]

lemma average1182 (V : I → Finset (Fin n)) (A : Finset I) (v : I → Fin n)
    (i : I) (m : i ∉ A) (pos : 0 < (V i).card) (F : Fin n → Score1181) :
    ∃ u, pair1182 (level1182 V (insert i A) (Function.update v i u)) F ≤
      pair1182 (level1182 V A v) (fun d => act1181 (share954 V i) (overlap1181 (V i) d) (F d)) := by
  by_contra! h
  have cap := sum_lt_sum_of_nonempty univ_nonempty (fun u _ => h u)
  unfold pair1182 at cap
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm (s:=univ) (t:=univ)
    (f:=fun u d => ∑ x, F d (level1182 V (insert i A) (Function.update v i u) x)
      (level1182 V (insert i A) (Function.update v i u) (x+d)))] at cap
  apply (ne_of_lt cap)
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun u x => F d
    (level1182 V (insert i A) (Function.update v i u) x)
    (level1182 V (insert i A) (Function.update v i u) (x+d))),mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [add1182 V A v i m]
  exact (step1181 _ pos _ _ _ _ _).symm
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

theorem choose1183 [DecidableEq I] (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (l : List I) (nd : l.Nodup) (F : Fin n → Score1181) :
    ∃ v, pair1182 (level1182 V l.toFinset v) F ≤
      (n:ℝ) * (∑ d, eval1181 (share954 V) (fun i => overlap1181 (V i) d) l (F d)) := by
  induction l generalizing F with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    simp [pair1182,level1182,eval1181,mul_sum]
  | cons i l ih =>
    obtain ⟨m,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨v,h⟩ := ih nd (fun d => act1181 (share954 V i) (overlap1181 (V i) d) (F d))
    obtain ⟨u,b⟩ := average1182 V l.toFinset v i (by simpa) (pos i) F
    refine ⟨Function.update v i u,?_⟩
    rw [List.toFinset_cons];exact b.trans h

lemma linear1183 (p q : I → ℝ) (l : List I) (F G : Score1181) (a : ℝ) :
    eval1181 p q l (fun x y => F x y+a*G x y)=
      eval1181 p q l F+a*eval1181 p q l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,eval1181,eval1181,← ih]
    congr 1
    funext x y
    unfold act1181
    ring

lemma one1183 (p q : I → ℝ) (l : List I) (f : ℕ → ℝ) :
    eval1181 p q l (fun x _ => f x) = trial482 (l.map p) f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,List.map_cons,trial482,← ih]
    congr 1
    funext x y
    unfold act1181
    ring

lemma tail1183 (p q : I → ℝ) (l : List I) (pos : ∀ i, 0 ≤ p i)
    (full : (l.map p).sum=1) (F : Score1181) (a : ℝ) (lo : 0 ≤ a) :
    eval1181 p q l (fun x y => F x y+a*falling482 11 x) ≤ eval1181 p q l F+a := by
  rw [linear1183 p q l F (fun x _ => falling482 11 x),one1183]
  have h := moments482 (l.map p) (by
    intro z m; obtain ⟨i,_,rfl⟩ := List.mem_map.mp m;exact pos i) 11
  rw [full,one_pow] at h
  exact add_le_add le_rfl (mul_le_of_le_one_right lo h)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

def blend1184 (a b t : ℝ) := (1-t)*a+t*b

lemma blendSum1184 (s : Finset I) (f g : I → ℝ) (t : ℝ) :
    (∑ i ∈ s, blend1184 (f i) (g i) t)=blend1184 (∑ i ∈ s, f i) (∑ i ∈ s, g i) t := by
  simp only [blend1184,sum_add_distrib,mul_sum]

lemma blendEval1184 (p q : I → ℝ) (l : List I) (F G : Score1181) (t : ℝ) :
    eval1181 p q l (fun a b => blend1184 (F a b) (G a b) t)=
      blend1184 (eval1181 p q l F) (eval1181 p q l G) t := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,eval1181,eval1181,← ih]
    congr 1
    funext a b
    unfold blend1184 act1181
    ring

lemma congr1184 (p q r : I → ℝ) (l : List I) (h : ∀ i ∈ l, q i=r i) (F : Score1181) :
    eval1181 p q l F=eval1181 p r l F := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [eval1181,eval1181,h i (by simp)]
    exact ih (fun j m => h j (by simp [m])) _

def separate1184 [DecidableEq I] (f : (I → ℝ) → ℝ) :=
  ∀ (q : I → ℝ) (i : I),
    f q=blend1184 (f (Function.update q i 0)) (f (Function.update q i 1)) (q i)

lemma affine1184 [DecidableEq I] (p : I → ℝ) (l : List I) (nd : l.Nodup) (F : Score1181) :
    separate1184 (fun q => eval1181 p q l F) := by
  intro q i
  induction l generalizing F with
  | nil => simp only [eval1181,blend1184];ring
  | cons j l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp nd
    simp only [eval1181]
    by_cases h : j=i
    · subst j
      have u (a : ℝ) (G : Score1181) : eval1181 p (Function.update q i a) l G = eval1181 p q l G :=
        congr1184 _ _ _ l (fun j t => Function.update_of_ne (by rintro rfl;contradiction) _ _) _
      rw [u,u,Function.update_self,Function.update_self,← blendEval1184]
      congr 1
      funext a b
      unfold blend1184 act1181
      ring
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact ih n _
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [DecidableEq I]

lemma cube1185 (f : (I → ℝ) → ℝ) (sep : separate1184 f) (s : Finset I)
    (q : I → ℝ) (range : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ r : I → ℝ, f q ≤ f r ∧ (∀ i ∈ s, r i=0 ∨ r i=1) ∧ ∀ i ∉ s, r i=q i := by
  induction s using Finset.induction_on generalizing q with
  | empty => exact ⟨q,le_rfl,by simp,by simp⟩
  | @insert i s m ih =>
    have pick : ∃ t : ℝ, (t=0 ∨ t=1) ∧ f q ≤ f (Function.update q i t) := by
      have l := sep q i
      unfold blend1184 at l
      obtain ⟨a,b⟩ := range i
      rcases le_total (f (Function.update q i 0)) (f (Function.update q i 1)) with c|c
      · exact ⟨1,.inr rfl,by nlinarith⟩
      exact ⟨0,.inl rfl,by nlinarith⟩
    obtain ⟨t,p,h⟩ := pick
    obtain ⟨r,a,b,c⟩ := ih (Function.update q i t) (by
      intro j
      by_cases g : j=i
      · subst j;rw [Function.update_self];rcases p with rfl|rfl <;> norm_num
      rw [Function.update_of_ne g];exact range j)
    refine ⟨r,h.trans a,?_,?_⟩
    · intro j l
      rcases mem_insert.mp l with rfl|v
      · rwa [c _ m,Function.update_self]
      exact b _ v
    intro j l
    simp only [mem_insert,not_or] at l
    rw [c _ l.2,Function.update_of_ne l.1]

noncomputable def prod1185 (q : I → ℝ) (i j : I) := if i=j then q i else q i*q j

lemma affineProd1185 (i j : I) : separate1184 (fun q => prod1185 q i j) := by
  intro q k
  by_cases a : i=k
  · subst i
    by_cases b : j=k
    · subst j;simp [prod1185,blend1184]
    simp [prod1185,blend1184,b,Ne.symm b]
  by_cases b : j=k
  · subst j;simp [prod1185,blend1184,a];ring
  simp only [prod1185,Function.update_of_ne a,Function.update_of_ne b,blend1184]
  ring

variable [Fintype I]

noncomputable def adjust1185 (a : I → ℝ) (B : I → I → ℝ) (c : ℝ) (q : I → ℝ) :=
  c+(∑ i, a i*q i)+(∑ i, ∑ j, B i j*prod1185 q i j)

lemma affineAdjust1185 (a : I → ℝ) (B : I → I → ℝ) (c : ℝ) :
    separate1184 (adjust1185 a B c) := by
  intro q k
  have one (i) : a i*q i=blend1184 (a i*Function.update q k 0 i) (a i*Function.update q k 1 i) (q k) := by
    by_cases h : i=k
    · subst i;simp [blend1184];ring
    simp [blend1184,h];ring
  have two (i j) : B i j*prod1185 q i j=blend1184 (B i j*prod1185 (Function.update q k 0) i j)
      (B i j*prod1185 (Function.update q k 1) i j) (q k) := by
    have h := affineProd1185 i j q k
    dsimp only at h
    rw [h]
    unfold blend1184;ring
  unfold adjust1185
  rw [sum_congr rfl (fun i _ => one i),sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => two i j))]
  simp only [blendSum1184]
  unfold blend1184
  ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

lemma sumOverlap1186 (S : Finset (Fin n)) (pos : 0 < S.card) :
    (∑ d, overlap1181 S d)=(S.card:ℝ) := by
  have p : (0:ℝ)<S.card := by exact_mod_cast pos
  unfold overlap1181
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total_hits,Nat.cast_mul]
  field_simp

lemma cross1186 (S T : Finset (Fin n)) (a : 0 < S.card) (b : 0 < T.card) :
    (∑ d, overlap1181 S d * overlap1181 T d) =
      (n:ℝ)*((∑ d, ((hit S T d).card:ℝ)^2) / ((n:ℝ)^3*(S.card/n:ℝ)*(T.card/n:ℝ))) := by
  have h := corr429 S T 0
  simp only [add_zero] at h
  have eq : (∑ d, ((hit S T d).card:ℝ)^2) =
      ∑ d, ((hit S S d).card:ℝ)*(hit T T d).card := by
    simp only [sq];exact_mod_cast h
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have sn : (0:ℝ)<S.card := by exact_mod_cast a
  have tn : (0:ℝ)<T.card := by exact_mod_cast b
  simp only [overlap1181,div_mul_div_comm,eq]
  simp only [div_eq_mul_inv,← sum_mul]
  field_simp

variable [DecidableEq I]

lemma expected1186 (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card) (i j : I) :
    (∑ d, prod1185 (fun k => overlap1181 (V k) d) i j)=(n:ℝ)*corr954 V i j := by
  by_cases h : i=j
  · subst j
    have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
    simp only [prod1185,corr954,if_true,sumOverlap1186 _ (pos i),share954]
    field_simp
  simp only [prod1185,corr954,if_neg h]
  exact cross1186 _ _ (pos i) (pos j)

lemma adjustSum1186 [Fintype I] (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (a : I → ℝ) (B : I → I → ℝ) (c : ℝ) :
    (∑ d, adjust1185 a B c (fun i => overlap1181 (V i) d)) =
      (n:ℝ)*(c+(∑ i, a i*share954 V i)+(∑ i, ∑ j, B i j*corr954 V i j)) := by
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  simp only [adjust1185,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  congr 1
  · congr 1
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sumOverlap1186 _ (pos i),share954]
    field_simp
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,expected1186 V pos]
  ring
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [Fintype I] [DecidableEq I]

def upper1187 (p : I → ℝ) (l : List I) (F : Score1181) (a : I → ℝ)
    (B : I → I → ℝ) (c h : ℝ) :=
  ∀ q : I → ℝ, (∀ i, q i=0 ∨ q i=1) →
    eval1181 p q l F + h + adjust1185 a B c q < 0

def lower1187 (n : ℕ) [NeZero n] (F : Score1181) (h : ℝ) :=
  ∀ f : Fin n → ℕ, (∑ x, f x)=n → ¬budget953 f →
    0 ≤ pair1182 f (fun _ x y => F x y + h*falling482 11 x)

lemma extend1187 (p : I → ℝ) (l : List I) (nd : l.Nodup) (pos : ∀ i, 0 ≤ p i)
    (full : (l.map p).sum=1) (F : Score1181) (a : I → ℝ) (B : I → I → ℝ) (c h : ℝ)
    (lo : 0 ≤ h) (high : upper1187 p l F a B c h)
    (q : I → ℝ) (b : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    eval1181 p q l (fun x y => F x y + h*falling482 11 x) + adjust1185 a B c q < 0 := by
  let f := fun u => eval1181 p u l F+h+adjust1185 a B c u
  have sep : separate1184 f := by
    intro u i
    have e := affine1184 p l nd F u i
    dsimp only at e
    unfold f
    rw [e,affineAdjust1185 a B c u i]
    unfold blend1184
    ring
  obtain ⟨r,k,g,_⟩ := cube1185 f sep univ q b
  exact lt_of_le_of_lt (add_le_add_left (tail1183 p q l pos full F h lo) _)
    (k.trans_lt (high r (fun i => g i (mem_univ i))))

omit [DecidableEq I] in
lemma total1187 (V : I → Finset (Fin n)) (total : ∑ i, (V i).card = n) (v : I → Fin n) :
    (∑ x, level1182 V univ v x)=n := by
  unfold level1182
  rw [sum_comm]
  apply Eq.trans _ total
  refine sum_congr rfl fun i _ => ?_
  have h := Equiv.sum_comp (Equiv.addRight (v i)) (fun x => if x ∈ V i then 1 else (0 : ℕ))
  exact h.trans (by simp)
end Gap

open Finset
namespace Gap
variable {n : ℕ} [NeZero n] {I : Type*}

variable [Fintype I] [DecidableEq I]

theorem shifts1188 (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (total : ∑ i, (V i).card = n) (l : List I) (nd : l.Nodup) (all : l.toFinset=univ)
    (F : Score1181) (a : I → ℝ) (B : I → I → ℝ) (c h : ℝ) (lo : 0 ≤ h)
    (mean : 0 ≤ c+(∑ i, a i*share954 V i)+(∑ i, ∑ j, B i j*corr954 V i j))
    (low : lower1187 n F h) (high : upper1187 (share954 V) l F a B c h) :
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0) := by
  let G : Fin n → Score1181 := fun _ x y => F x y+h*falling482 11 x
  let q := fun d i => overlap1181 (V i) d
  let p := share954 V
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have nonneg (i) : 0 ≤ p i := div_nonneg (by positivity) nn.le
  have full : (l.map p).sum=1 := by
    rw [← List.sum_toFinset _ nd,all]
    unfold p share954
    simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    exact mul_inv_cancel₀ nn.ne'
  have bound (d i) : 0 ≤ q d i ∧ q d i ≤ 1 := by
    have vi : (0:ℝ)<(V i).card := by exact_mod_cast pos i
    exact ⟨div_nonneg (by positivity) vi.le,(div_le_one vi).mpr (by exact_mod_cast hit_le _ _ _)⟩
  have neg : (∑ d, (eval1181 p (q d) l (G d)+adjust1185 a B c (q d))) < ∑ _ : Fin n, (0:ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun d _ =>
      extend1187 p l nd nonneg full F a B c h lo high _ (bound d))
  rw [sum_add_distrib,sum_const_zero] at neg
  have pay : 0 ≤ ∑ d, adjust1185 a B c (q d) := by
    unfold q
    rw [adjustSum1186 V pos]
    exact mul_nonneg nn.le mean
  have win : (∑ d, eval1181 p (q d) l (G d)) < 0 := by linarith
  obtain ⟨v,g⟩ := choose1183 V pos l nd G
  rw [all] at g
  refine ⟨v,?_⟩
  by_contra no
  exact (not_lt_of_ge (low _ (total1187 V total v) no)) (g.trans_lt (mul_neg_of_pos_of_neg nn win))
end Gap

open Finset
namespace Gap

abbrev IX := Fin 10
abbrev Vec1195 := IX → ℤ
abbrev Mat1195 := IX → Vec1195

def gram1195 (w : List Vec1195) (i j : IX) : ℤ :=
  (w.map (fun v => v i * v j)).sum

noncomputable def dot1195 (x : IX → ℝ) (g : Vec1195) := ∑ i, x i * g i

noncomputable def form1195 (x : IX → ℝ) (M : Mat1195) :=
  ∑ i, ∑ j, x i * x j * (M i j : ℝ)

lemma formAdd1195 (x : IX → ℝ) (M N : Mat1195) :
    form1195 x (fun i j => M i j + N i j) = form1195 x M + form1195 x N := by
  simp only [form1195,Int.cast_add,mul_add,sum_add_distrib]

lemma rank1195 (x : IX → ℝ) (v w : Vec1195) :
    form1195 x (fun i j => v i * w j) = dot1195 x v * dot1195 x w := by
  simp only [dot1195,form1195,Int.cast_mul,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma gramPos1195 (x : IX → ℝ) (w : List Vec1195) :
    0 ≤ form1195 x (gram1195 w) := by
  induction w with
  | nil => simp [form1195,gram1195]
  | cons v w ih =>
    have e : gram1195 (v::w) = fun i j => v i*v j+gram1195 w i j := by
      funext i j
      simp [gram1195]
    rw [e,formAdd1195,rank1195]
    exact add_nonneg (mul_self_nonneg _) ih

end Gap

open Finset
namespace Gap

def cone1196 (g : Vec1195) (M : Mat1195) :=
  ∀ x : IX → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dot1195 x g → 0 ≤ form1195 x M

def checks1196 (g : Vec1195) (M : Mat1195) (d : ℤ) (v : Vec1195) (w : List Vec1195) :=
  0 < d ∧ (∀ i, 0 ≤ v i) ∧ ∀ i j,
    v i * g j + g i * v j + gram1195 w i j ≤ d * M i j

theorem coneOf1196 {g : Vec1195} {M : Mat1195} (d : ℤ) (v : Vec1195)
    (w : List Vec1195) (ok : checks1196 g M d v w) : cone1196 g M := by
  obtain ⟨hd,hv,e⟩ := ok
  intro x hx hg
  have pos : 0 ≤ dot1195 x v := sum_nonneg fun i _ =>
    mul_nonneg (hx i) (by exact_mod_cast hv i)
  have lower : 0 ≤ form1195 x (fun i j => v i*g j + g i*v j + gram1195 w i j) := by
    rw [formAdd1195,formAdd1195,rank1195,rank1195]
    exact add_nonneg (add_nonneg (mul_nonneg pos hg) (mul_nonneg hg pos)) (gramPos1195 x w)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<d by exact_mod_cast hd)
  refine lower.trans ?_
  simp only [form1195,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr (e i j))
    (mul_nonneg (hx i) (hx j))
  rw [Int.cast_mul d,mul_left_comm] at h
  exact h

end Gap

open Finset
namespace Gap

def tilt1198 (i j : IX) (g : Vec1195) : Vec1195 :=
  fun k => g k + if k=j then g i else 0

def skew1198 (i j : IX) (M : Mat1195) : Mat1195 := fun k =>
  tilt1198 i j (fun l => tilt1198 i j (fun a => M a l) k)

noncomputable def rise1198 (i j : IX) (x : IX → ℝ) : IX → ℝ :=
  fun k => x k + if k=i then x j else 0

lemma shift1198 (i j : IX) (x c : IX → ℝ) :
    (∑ k, x k * (c k + if k=j then c i else 0)) = ∑ k, rise1198 i j x k * c k := by
  simp [rise1198,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite]

lemma dot1198 (i j : IX) (x : IX → ℝ) (g : Vec1195) :
    dot1195 x (tilt1198 i j g) = dot1195 (rise1198 i j x) g := by
  simp only [dot1195,tilt1198,Int.cast_add,apply_ite Int.cast,Int.cast_zero]
  exact shift1198 i j x (fun k => g k)

lemma form1198 (i j : IX) (x : IX → ℝ) (M : Mat1195) :
    form1195 x (skew1198 i j M) = form1195 (rise1198 i j x) M := by
  simp only [form1195,mul_assoc,← mul_sum]
  change (∑ k, x k * dot1195 x (skew1198 i j M k)) = _
  unfold skew1198
  simp only [dot1198]
  simp only [dot1195,mul_sum]
  rw [sum_comm,sum_comm (f:=fun k l => rise1198 i j x k * (rise1198 i j x l * (M k l : ℝ)))]
  refine sum_congr rfl fun l _ => ?_
  have h := congrArg (fun z => rise1198 i j x l * z)
    (dot1198 i j x (fun k => M k l))
  simp only [dot1195,mul_sum] at h
  convert h using 1 <;> exact sum_congr rfl fun k _ => by ring

end Gap

open Finset
namespace Gap

lemma side1199 {g : Vec1195} {M : Mat1195} {i j : IX} (ne : i ≠ j)
    (test : cone1196 (tilt1198 i j g) (skew1198 i j M))
    (x : IX → ℝ) (pos : ∀ a, 0 ≤ x a) (ok : 0 ≤ dot1195 x g)
    (h : x j ≤ x i) : 0 ≤ form1195 x M := by
  let y := fun k => x k - if k=i then x j else 0
  have he : rise1198 i j y=x := by
    funext a
    simp [rise1198,y,ne.symm]
  have p (a) : 0 ≤ y a := by
    unfold y
    split
    · subst a
      exact sub_nonneg.mpr h
    · simpa using pos a
  simpa only [form1198,he] using test y p (by rw [dot1198,he];exact ok)

lemma both1199 {g : Vec1195} {M : Mat1195} (i j : IX) (ne : i ≠ j)
    (l : cone1196 (tilt1198 i j g) (skew1198 i j M))
    (r : cone1196 (tilt1198 j i g) (skew1198 j i M)) : cone1196 g M := by
  intro x p ok
  exact (le_total (x j) (x i)).elim (side1199 ne l x p ok) (side1199 ne.symm r x p ok)

end Gap

open Finset
namespace Gap
def g_1 : Vec1195 := (fun i => [-7938000,3834054,5292000,5953500,6350400,7276500,7371000,7441875,7497000,7938000].getD i.val 0)
def g_2 : Vec1195 := (fun i => [-7938000,3633840,5586000,6174000,6879600,7350000,7434000,7717500,7742000,7938000].getD i.val 0)
def g_3 : Vec1195 := (fun i => [-7938000,-7938000,10584000,12899250,14288400,15876000,15876000,15876000,15876000,15876000].getD i.val 0)
def g_4 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,19845000,23814000,23814000,23814000,23814000,23814000,23814000].getD i.val 0)
def g_5 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,28576800,31752000,31752000,31752000,31752000,31752000].getD i.val 0)
def g_6 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,37044000,39690000,39690000,39690000,39690000].getD i.val 0)
def g_7 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,45360000,47628000,47628000,47628000].getD i.val 0)
def g_8 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,53581500,55566000,55566000].getD i.val 0)
def g_9 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,61740000,63504000].getD i.val 0)
def g_10 : Vec1195 := (fun i => [-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,-7938000,69854400].getD i.val 0)
def g_11 : Vec1195 := (fun i => [-7938000,3969000,3969000,3969000,3969000,3969000,3969000,3969000,3969000,3969000].getD i.val 0)
def g_12 : Vec1195 := (fun i => [-7938000,0,7938000,7938000,7938000,7938000,7938000,7938000,7938000,7938000].getD i.val 0)
def g_13 : Vec1195 := (fun i => [-7938000,3333960,5821200,7144200,7302960,7938000,7938000,7938000,7938000,7938000].getD i.val 0)
def g_14 : Vec1195 := (fun i => [-7938000,3402000,5670000,6520500,7257600,7560000,7614000,7938000,7938000,7938000].getD i.val 0)
def R_0 : Mat1195 := (fun j => [(fun i => [-804462702,-721856578,519572848,1147665800,1749676686,2312937803,2855032234,3217562811,3350608830,3350608830].getD i.val 0),
  (fun i => [-721856578,1067447030,221554748,-204422263,-650181731,-1000091090,-1307156547,-948426411,273200793,2436454874].getD i.val 0),
  (fun i => [519572848,221554748,65491160,-62074692,-156030769,-226072243,-290339180,-206367989,-36973150,-467655201].getD i.val 0),
  (fun i => [1147665800,-204422263,-62074692,58929771,145865683,210382242,270030335,191561140,35417461,445003474].getD i.val 0),
  (fun i => [1749676686,-650181731,-156030769,145865683,418916860,629940088,821979404,588269446,85885054,1094803289].getD i.val 0),
  (fun i => [2312937803,-1000091090,-226072243,210382242,629940088,954639920,1244670991,898036850,123497402,1575896237].getD i.val 0),
  (fun i => [2855032234,-1307156547,-290339180,270030335,821979404,1244670991,1619428541,1199804813,157705942,2019544730].getD i.val 0),
  (fun i => [3217562811,-948426411,-206367989,191561140,588269446,898036850,1199804813,847447780,113120999,1433128784].getD i.val 0),
  (fun i => [3350608830,273200793,-36973150,35417461,85885054,123497402,157705942,113120999,21064506,265382482].getD i.val 0),
  (fun i => [3350608830,2436454874,-467655201,445003474,1094803289,1575896237,2019544730,1433128784,265382482,3350608830].getD i.val 0)].getD j.val (fun _ => 0))
def R_1 : Mat1195 := (fun j => [(fun i => [-1495107,-769303,993361,1874842,2707448,3498363,4278014,5050464,5818195,6226628].getD i.val 0),
  (fun i => [-769303,1282353,208875,-332979,-854454,-501670,-227187,-100655,-41153,-223410].getD i.val 0),
  (fun i => [993361,208875,10944,-30212,-77588,-45328,-20485,-8765,-3581,-252582].getD i.val 0),
  (fun i => [1874842,-332979,-30212,87021,221549,130798,59236,26840,13285,666605].getD i.val 0),
  (fun i => [2707448,-854454,-77588,221549,569768,334791,152553,70773,29480,1739180].getD i.val 0),
  (fun i => [3498363,-501670,-45328,130798,334791,196426,88906,39429,16632,1049143].getD i.val 0),
  (fun i => [4278014,-227187,-20485,59236,152553,88906,40684,41877,47185,484963].getD i.val 0),
  (fun i => [5050464,-100655,-8765,26840,70773,39429,41877,8126,3816,204207].getD i.val 0),
  (fun i => [5818195,-41153,-3581,13285,29480,16632,47185,3816,1542,142489].getD i.val 0),
  (fun i => [6226628,-223410,-252582,666605,1739180,1049143,484963,204207,142489,6226628].getD i.val 0)].getD j.val (fun _ => 0))
def R_2 : Mat1195 := (fun j => [(fun i => [-20287331000,-8891385000,12963028000,24683901000,29848350000,45679833000,56147195000,66079337000,76544147000,84558022000].getD i.val 0),
  (fun i => [-8891385000,15217965000,2087167000,-4911407000,-6912729000,-17885672000,-25211736000,-32534431000,-32883192000,-17791253000].getD i.val 0),
  (fun i => [12963028000,2087167000,1596278000,-2269986000,-8591926000,-1900626000,-3899384000,-5371701000,-5151476000,-11420747000].getD i.val 0),
  (fun i => [24683901000,-4911407000,-2269986000,3596773000,11886126000,5048457000,8881335000,11593407000,11582769000,16533583000].getD i.val 0),
  (fun i => [29848350000,-6912729000,-8591926000,11886126000,48396476000,4894172000,14602497000,20679868000,19660325000,60239315000].getD i.val 0),
  (fun i => [45679833000,-17885672000,-1900626000,5048457000,4894172000,24477353000,29421797000,51270801000,38337043000,19359438000].getD i.val 0),
  (fun i => [56147195000,-25211736000,-3899384000,8881335000,14602497000,29421797000,41993243000,54320183000,54902015000,33161780000].getD i.val 0),
  (fun i => [66079337000,-32534431000,-5371701000,11593407000,20679868000,51270801000,54320183000,70359007000,71068195000,45015968000].getD i.val 0),
  (fun i => [76544147000,-32883192000,-5151476000,11582769000,19660325000,38337043000,54902015000,71068195000,71520287000,84558022000].getD i.val 0),
  (fun i => [84558022000,-17791253000,-11420747000,16533583000,60239315000,19359438000,33161780000,45015968000,84558022000,84558022000].getD i.val 0)].getD j.val (fun _ => 0))
def R_3 : Mat1195 := (fun j => [(fun i => [-14300452000,-2026086000,6357365000,17314496000,23353275000,29592431000,37103131000,43926915000,51868528000,59632013000].getD i.val 0),
  (fun i => [-2026086000,5772665000,749658000,-3276173000,-6014315000,-7207950000,-12988333000,-17136368000,-16897447000,-17140919000].getD i.val 0),
  (fun i => [6357365000,749658000,8568044000,-3395997000,-9968016000,-15978218000,-12762278000,-10665347000,-11410316000,-10703395000].getD i.val 0),
  (fun i => [17314496000,-3276173000,-3395997000,3025814000,6317531000,9343110000,11777320000,12771187000,13082257000,13457471000].getD i.val 0),
  (fun i => [23353275000,-6014315000,-9968016000,6317531000,17571095000,24065163000,25512719000,26918952000,28025345000,27891385000].getD i.val 0),
  (fun i => [29592431000,-7207950000,-15978218000,9343110000,24065163000,35813970000,36178720000,36950205000,38027472000,36940125000].getD i.val 0),
  (fun i => [37103131000,-12988333000,-12762278000,11777320000,25512719000,36178720000,43729113000,49939190000,50674415000,50512335000].getD i.val 0),
  (fun i => [43926915000,-17136368000,-10665347000,12771187000,26918952000,36950205000,49939190000,59632013000,59632013000,59632013000].getD i.val 0),
  (fun i => [51868528000,-16897447000,-11410316000,13082257000,28025345000,38027472000,50674415000,59632013000,59632013000,59632013000].getD i.val 0),
  (fun i => [59632013000,-17140919000,-10703395000,13457471000,27891385000,36940125000,50512335000,59632013000,59632013000,59632013000].getD i.val 0)].getD j.val (fun _ => 0))
def test1200 (t : Fin 14) : Vec1195 := [g_1,g_2,g_3,g_4,g_5,g_6,g_7,g_8,g_9,g_10,g_11,g_12,g_13,g_14].getD t.val g_1
def matrix1200 (m : Fin 4) : Mat1195 := [R_0,R_1,R_2,R_3].getD m.val R_0
def cones1200 (M : Mat1195) := ∀ t, cone1196 (test1200 t) M
set_option maxHeartbeats 1000000 in
lemma valid0_1 : cone1196 g_1 R_0 := by
  apply coneOf1196 10000 (fun i => [1500767,0,0,0,0,0,0,0,3,35].getD i.val 0)
    [(fun i => [3853762,-3143595,-772743,723649,2044991,3059481,3967108,2851963,426302,5430955].getD i.val 0),
     (fun i => [964322,-889681,240138,-256014,83108,430894,675258,583479,-169219,-2000264].getD i.val 0),
     (fun i => [1938,-2450,3267,-3322,-2646,-1284,-682,338,8,49501].getD i.val 0),
     (fun i => [-6061,7262,-8533,8690,6624,2713,897,-1562,-15049,67636].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_2 : cone1196 g_2 R_0 := by
  apply coneOf1196 100000000 (fun i => [14165966135,0,0,0,0,0,0,0,38464,354562].getD i.val 0)
    [(fun i => [372455103,-313040676,-77611985,72723463,204357075,305298375,395700563,284328717,42866792,545914063].getD i.val 0),
     (fun i => [75670732,-93474905,22899076,-24564350,11230965,47494802,73235895,62451973,-16312752,-192199135].getD i.val 0),
     (fun i => [56469,-317053,337164,-343971,-242302,-84848,-4596,85390,956,5037686].getD i.val 0),
     (fun i => [-233756,888237,-846643,865276,572982,144881,-82610,-286945,-1478866,6737289].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_3 : cone1196 g_3 R_0 := by
  apply coneOf1196 100 (fun i => [5603,0,0,0,0,0,0,0,0,0].getD i.val 0)
    [(fun i => [-91974,308442,78579,-73771,-203628,-302804,-391933,-281172,-43569,-554137].getD i.val 0),
     (fun i => [-6108,-107710,19323,-21208,20575,61403,91253,75388,-14333,-167013].getD i.val 0),
     (fun i => [615,976,-859,885,413,92,-160,-350,-1498,6626].getD i.val 0),
     (fun i => [-152,349,147,-216,1415,-398,-500,-347,-6,1519].getD i.val 0),
     (fun i => [-193,-585,300,-271,-1035,148,305,314,1,5011].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_4 : cone1196 g_4 R_0 := by
  apply coneOf1196 100000000 (fun i => [5567069196,428772,0,0,0,0,0,0,10754,1664129].getD i.val 0)
    [(fun i => [-73246011,309206829,78444710,-73606278,-203765383,-303216378,-392547161,-281681520,-43464434,-552829199].getD i.val 0),
     (fun i => [50643206,-105536975,19860917,-21771939,19202081,59350538,88583770,73482095,-14591357,-170788523].getD i.val 0),
     (fun i => [-123970,279278,-34290,39245,813194,-174347,-252198,-203329,-11343,-1127022].getD i.val 0),
     (fun i => [241606,33695,462453,-464453,1073534,-462678,-484644,-251247,56554,5035851].getD i.val 0),
     (fun i => [-862151,968710,-904842,926405,666780,139140,-109715,-323394,-1950622,11567945].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_5 : cone1196 g_5 R_0 := by
  apply coneOf1196 10000 (fun i => [555803,0,0,19,0,0,0,0,0,100].getD i.val 0)
    [(fun i => [747653,-3091176,-784473,736079,2037549,3031890,3925100,2816442,434762,5529604].getD i.val 0),
     (fun i => [-2453,2601,-3333,-9743,2605,1238,598,-424,1491,26760].getD i.val 0),
     (fun i => [-468745,1057471,-197938,218285,-192705,-594766,-887483,-736054,145934,1703855].getD i.val 0),
     (fun i => [-9936,12206,-12191,2632,8492,2545,-674,-3640,-17847,120205].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_6 : cone1196 g_6 R_0 := by
  apply coneOf1196 10000 (fun i => [554773,0,0,18,31,0,0,0,0,72].getD i.val 0)
    [(fun i => [769148,-3090679,-784575,736243,2037524,3031586,3924648,2816074,434837,5530609].getD i.val 0),
     (fun i => [-1231,3587,-141,-2239,11224,-2522,-3529,-2756,305,1621].getD i.val 0),
     (fun i => [-740,-1609,-3956,-8645,-12334,4943,5506,3195,1268,30784].getD i.val 0),
     (fun i => [-413390,1058915,-197564,217713,-193767,-596361,-889459,-737479,145748,1701304].getD i.val 0),
     (fun i => [-8320,12884,-12643,3134,8540,2456,-844,-3978,-17611,111547].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_7 : cone1196 g_7 R_0 := by
  apply coneOf1196 10000 (fun i => [554502,0,0,46,24,83,0,0,0,55].getD i.val 0)
    [(fun i => [776355,-3090440,-784626,736502,2037513,3031249,3924393,2815891,434877,5531180].getD i.val 0),
     (fun i => [8854,-16372,13092,-2206,-7733,-13227,3948,6513,17213,-108118].getD i.val 0),
     (fun i => [1650,-5066,88,2854,-15013,2436,5093,3946,-417,-1483].getD i.val 0),
     (fun i => [3299,-12640,-2759,-3378,-3080,-39473,15612,11297,113,19390].getD i.val 0),
     (fun i => [-394287,1059546,-197355,217749,-193965,-597668,-890387,-738037,145663,1699907].getD i.val 0),
     (fun i => [-1617,2600,-2847,-7417,-10450,17278,122,-659,1377,22474].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_8 : cone1196 g_8 R_0 := by
  apply both1199 0 9 (by decide)
  · apply coneOf1196 1000000 (fun i => [55388292,0,0,3776,1913,4192,0,0,0,40839652].getD i.val 0)
      [(fun i => [-8116062,31216068,7779630,-7292990,-20423850,-30482920,-39500789,-28374216,-4301179,-13902350].getD i.val 0),
       (fun i => [-9734,34520,1417,-819,-20733,133321,-36654,-27859,-206,-13].getD i.val 0),
       (fun i => [17139,-62746,-7817,6774,-156678,-13212,71759,53204,3693,5].getD i.val 0),
       (fun i => [-2585622,8358005,-1823406,1986423,-1238003,-4457249,-6752562,-5684466,1321859,63773192].getD i.val 0),
       (fun i => [1508955,-4805335,1260264,-1355745,482342,2362403,3674694,3164454,-894171,33115948].getD i.val 0)]
    unfold checks1196
    decide +kernel
  · apply coneOf1196 1000000 (fun i => [38543936,0,0,3953,3184,4997,15069,0,9,2085].getD i.val 0)
      [(fun i => [-4563939,-10796469,1919487,-2122933,2085273,6182702,9177191,7566197,-1465877,-16605563].getD i.val 0),
       (fun i => [18547486,-30833991,-7857825,7377432,20358290,30271597,39178610,28110120,4345128,55416765].getD i.val 0),
       (fun i => [186,-119651,-7556,34042,-320017,95713,37597,97904,-5687,54915].getD i.val 0),
       (fun i => [-59034214,94490,-206365,209759,185820,125001,103505,26177,131686,1607333].getD i.val 0),
       (fun i => [-229,-78019,-2251,-28872,-4034,59831,-262632,62534,13006,59661].getD i.val 0),
       (fun i => [187,67644,-50592,-73000,-44201,-2247,184883,-28608,-12022,374714].getD i.val 0),
       (fun i => [2331,-40600,-62394,83845,141000,89085,-593569,62381,-129777,618142].getD i.val 0)]
    unfold checks1196
    decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_9 : cone1196 g_9 R_0 := by
  apply both1199 0 8 (by decide)
  · apply coneOf1196 1000000000000 (fun i => [53418310309645,34698348734274,0,3417060811344,2608048527811,1623285852280,284039444386,1105339007106,15978265742555,0].getD i.val 0)
      [(fun i => [46215374,301404017,84725756,-46518714,-481856894,569604794,-247028589,1413835366,-677273589,-625180556].getD i.val 0),
       (fun i => [-2403615478,-27575536986,-6567572011,8085478213,21107004671,31201224681,39839266299,29338140995,52199820656,45180974142].getD i.val 0),
       (fun i => [-411568505,1446684869,346009482,-415931605,2755296572,1199302331,-1255450747,388493440,138649772,-2514059243].getD i.val 0),
       (fun i => [771803427,16077065969,833437608,6296578871,2272795134,-1516064876,-2793812287,-1098953614,-27064666709,-6094041025].getD i.val 0),
       (fun i => [-10189519,-13897512,-6188805,-1319682,85692017,-471701583,18869399,246576656,74351832,45535124].getD i.val 0),
       (fun i => [-5104429362,4066695026,207604132,385682991,-1338839880,-200324325,-1375911622,-150099398,21513708053,-1410000059].getD i.val 0),
       (fun i => [-3309634466,24097864279,-4634809081,-2798793071,-165141397,1603380015,5042990891,910303833,-16665932276,35537681105].getD i.val 0)]
    unfold checks1196
    decide +kernel
  · apply coneOf1196 10000 (fun i => [309211,65153,2,36,17,47,1,240,0,16].getD i.val 0)
      [(fun i => [2698893,10795,-36552,43111,-100851,-230466,-332108,-282506,30246,342668].getD i.val 0),
       (fun i => [-1775492,3201217,786954,-739300,-2032330,-3019232,-3906483,-2799099,-436748,-5552461].getD i.val 0),
       (fun i => [-2681513,730953,-184345,203015,-194694,-584574,-869440,-713981,136980,1595143].getD i.val 0),
       (fun i => [381586,885606,-7388,3230,101007,183598,251399,213421,122,16603].getD i.val 0),
       (fun i => [-119,71,556,2431,-4062,20852,-17583,-1628,-945,-1463].getD i.val 0),
       (fun i => [-86,37,-233,897,-9521,775,13657,-284,-72,-419].getD i.val 0),
       (fun i => [1372,-1202,-9079,5780,-5694,-42657,-27327,51943,-12293,76115].getD i.val 0),
       (fun i => [-37,-6,-4879,-9751,-8242,14638,-7313,398,387,39638].getD i.val 0),
       (fun i => [-1735,1916,-5499,960,23379,14042,51859,-74111,-8086,34791].getD i.val 0)]
    unfold checks1196
    decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_10 : cone1196 g_10 R_0 := by
  apply coneOf1196 1000000 (fun i => [53366472,44192686,18,87689,56049,69,9,31,24767,117].getD i.val 0)
    [(fun i => [5958832,23435148,7720828,-7431855,-20367090,-30200342,-39107114,-28105926,-4374445,-54351889].getD i.val 0),
     (fun i => [2633547,-34371380,2367799,-1294870,220773,1623737,2954534,2952118,-1029621,-19122096].getD i.val 0),
     (fun i => [-51566,-862,72762,0,0,0,37522,0,0,448230].getD i.val 0),
     (fun i => [-1582,-3591,-3375,-2917,-6232,-65957,75663,4924,237,14141].getD i.val 0),
     (fun i => [554551,6200773,510590,-1843634,2183091,6316401,9013765,6980320,-1121971,-5498477].getD i.val 0),
     (fun i => [218,-553,57,-2614,-7282,8870,8439,-5501,1963,-1835].getD i.val 0),
     (fun i => [-12676,-21369,-12917,-13769,-25869,-7832,-65950,46470,-2973,112499].getD i.val 0),
     (fun i => [2832,-6711,8318,-115820,413260,-183142,-253401,-74950,48899,-23876].getD i.val 0),
     (fun i => [-23603,-43914,-28465,-11296,44831,69432,85995,-239092,-24071,209933].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_11 : cone1196 g_11 R_0 := by
  apply coneOf1196 100 (fun i => [19593,0,0,0,0,0,0,0,0,1].getD i.val 0)
    [(fun i => [464644,-315938,-76728,71786,204515,306602,397796,286176,42250,538613].getD i.val 0),
     (fun i => [0,-331,329,-336,-229,-67,17,100,0,4928].getD i.val 0),
     (fun i => [-35257,-19359,333,-659,7090,14013,19464,15081,-536,-5802].getD i.val 0),
     (fun i => [-111887,80896,-25705,27173,-3350,-35510,-57622,-51166,17842,211726].getD i.val 0),
     (fun i => [-50,948,-844,864,547,98,-146,-335,-1474,6687].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_12 : cone1196 g_12 R_0 := by
  apply coneOf1196 1000000 (fun i => [87127862,0,0,0,0,0,0,0,374,3403].getD i.val 0)
    [(fun i => [23096954,-30965155,-7833745,7350932,20383401,30347181,39293492,28200726,4339251,55207711].getD i.val 0),
     (fun i => [86,33569,14745,-21380,135363,-38829,-48699,-33621,-585,149968].getD i.val 0),
     (fun i => [3085060,-10389811,2027090,-2209689,1808175,5767804,8642694,7192117,-1485708,-17368550].getD i.val 0),
     (fun i => [-4256045,-771404,-54366,41694,356130,622517,841567,633885,22098,299258].getD i.val 0),
     (fun i => [3213,-92953,85020,-87610,-40884,-11826,12076,31728,146677,-660886].getD i.val 0),
     (fun i => [222,-58212,30052,-27018,-105389,14587,30185,31181,210,492859].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_13 : cone1196 g_13 R_0 := by
  apply coneOf1196 10000 (fun i => [1299880,0,0,0,0,0,0,0,3,31].getD i.val 0)
    [(fun i => [3388513,-3140948,-773423,724323,2044720,3058201,3965108,2850237,426751,5436579].getD i.val 0),
     (fun i => [1046855,-898199,237909,-254076,88391,439167,685938,591157,-168095,-1984820].getD i.val 0),
     (fun i => [-51268,-30917,8262,-8819,2963,15048,23540,20313,12108,-63468].getD i.val 0),
     (fun i => [67203,24285,3228,-2835,-12834,-21035,-27972,-20695,8617,-27799].getD i.val 0),
     (fun i => [879,-3112,3465,-3533,-2549,-982,-199,761,13,52219].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid0_14 : cone1196 g_14 R_0 := by
  apply coneOf1196 100000000 (fun i => [13781726593,0,0,0,0,0,0,0,31048,320554].getD i.val 0)
    [(fun i => [361922321,-313081321,-77588871,72696359,204348808,305303662,395715426,284345858,42850955,545728748].getD i.val 0),
     (fun i => [80176385,-92991765,22975111,-24643395,10939244,47038212,72632425,62011139,-16355278,-192718660].getD i.val 0),
     (fun i => [-21764966,-8388566,15910,-156786,3210344,6193619,8558817,6596908,-50874,-1254688].getD i.val 0),
     (fun i => [220996,-907869,859863,-879122,-580337,-143494,88984,295416,1493609,-6709483].getD i.val 0),
     (fun i => [10997,-338950,341698,-348982,-239015,-73177,13050,100217,-1106,5135213].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_1 : cone1196 g_1 R_1 := by
  apply both1199 0 1 (by decide)
  · apply coneOf1196 100000000 (fun i => [19392313,22867072,0,0,232,966,477,594,791,0].getD i.val 0)
      [(fun i => [3776134,806738,-1040917,2914223,7489018,4402771,2004352,887745,371356,23794292].getD i.val 0),
       (fun i => [154,2439474,2965,-8246,-7015,2137,-580,-334,-811,-68354].getD i.val 0),
       (fun i => [6546,3326,-40087,136481,152662,163063,-63183,-19303,-47219,662148].getD i.val 0),
       (fun i => [-11998436,41239,-54955,46655,197535,173762,105767,-14311,17700,2379895].getD i.val 0),
       (fun i => [-8987,4162,-11549,53622,-376048,105839,-71741,14050,6396,40856].getD i.val 0),
       (fun i => [-22128,-9739,4767,-18056,-421146,-52119,139543,49887,-17751,-59611].getD i.val 0),
       (fun i => [-1970,16387,-25252,102979,-26772,-283599,-17188,3201,1826,238886].getD i.val 0),
       (fun i => [8342,889,-2795,29757,-55510,15808,24138,-16165,1256,-165982].getD i.val 0),
       (fun i => [351238,31455,-51530,-416811,-709055,-89783,57027,-107980,6228,7058988].getD i.val 0)]
    unfold checks1196
    decide +kernel
  · apply coneOf1196 1000000 (fun i => [233931,0,0,0,0,0,0,0,0,0].getD i.val 0)
      [(fun i => [346228,-1127379,-103809,292741,751414,441195,201203,89478,37766,2347638].getD i.val 0),
       (fun i => [-155307,-7980,-362,1550,5733,3162,-50,-58,14,2444].getD i.val 0),
       (fun i => [6519,-28318,1134,-4970,28649,11391,-6449,-5487,1333,-6430].getD i.val 0),
       (fun i => [-314,1147,54,-220,-826,-522,2517,-705,3,-489].getD i.val 0),
       (fun i => [-689,-7962,2441,-13622,17751,3078,2840,2064,-477,17788].getD i.val 0),
       (fun i => [-23496,85932,3142,-23397,-56415,-34075,1296,4874,10086,86357].getD i.val 0),
       (fun i => [-6728,52635,-11230,-22404,-28153,-20529,-11985,-7715,-2966,839587].getD i.val 0)]
    unfold checks1196
    decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_2 : cone1196 g_2 R_1 := by
  apply both1199 0 1 (by decide)
  · apply coneOf1196 100000000 (fun i => [18459412,21663664,0,0,219,949,472,459,766,0].getD i.val 0)
      [(fun i => [4232218,801577,-1040909,2914572,7490475,4404297,2003661,886775,371372,23790594].getD i.val 0),
       (fun i => [-45,2313813,2624,-6967,-6015,2636,-694,-418,-963,-63943].getD i.val 0),
       (fun i => [5966,3296,-10262,76455,-240226,55496,15263,-22000,4248,-265696].getD i.val 0),
       (fun i => [-11202599,41035,-56104,43524,148464,166167,103364,4397,17450,2472731].getD i.val 0),
       (fun i => [-2025,-13779,20696,-88427,-63957,291137,-13964,4920,-31,-153562].getD i.val 0),
       (fun i => [-1295,4067,39199,-132546,-162989,-158101,56938,19056,47682,-657013].getD i.val 0),
       (fun i => [-5574,-7731,1580,-15597,-487934,-50402,101110,61800,-15763,80973].getD i.val 0),
       (fun i => [-4799,9613,-15767,38335,-202275,-5344,-134144,30625,6890,421312].getD i.val 0),
       (fun i => [368668,33611,-51234,-415222,-690337,-92621,64360,-113919,6397,7027003].getD i.val 0)]
    unfold checks1196
    decide +kernel
  · apply coneOf1196 10000000000 (fun i => [2200217063,0,0,0,0,0,0,824,854,0].getD i.val 0)
      [(fun i => [26095774,-112779745,-10373325,29224554,75217187,44136357,20109350,8941605,3774713,234897355].getD i.val 0),
       (fun i => [-167347,2080097,-235797,1277343,-2827657,-826861,107965,79364,159,-1300029].getD i.val 0),
       (fun i => [-19267964,-713011,-39773,158418,496425,282654,-8048,-11161,2316,398468].getD i.val 0),
       (fun i => [-541511,1658715,147689,-961637,-684535,-681757,923147,654374,-168567,2564308].getD i.val 0),
       (fun i => [15943,-88696,-6364,26391,56452,41705,-245546,75701,-1498,52458].getD i.val 0),
       (fun i => [-1681527,7941635,435896,-2940896,-4596383,-3149487,135771,490967,1022888,8680514].getD i.val 0),
       (fun i => [-211681,5545775,-1149820,-2071045,-3195957,-2163903,-1229361,-780665,-278027,83551458].getD i.val 0)]
    unfold checks1196
    decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_3 : cone1196 g_3 R_1 := by
  apply coneOf1196 10000000000 (fun i => [946283014,0,0,0,0,0,0,354,100,0].getD i.val 0)
    [(fun i => [7775556,-112824215,-10367408,29201264,75274178,44154374,20096482,8941202,3770947,234831331].getD i.val 0),
     (fun i => [-143850,-1486330,191800,-1056293,2129394,585955,105490,-28843,-30355,1244896].getD i.val 0),
     (fun i => [-221,89433,295,7988,-84250,-40756,198686,-78094,7115,-102200].getD i.val 0),
     (fun i => [-61443,2572984,81925,-566459,-1795194,-1052503,1240200,614822,-158704,1780295].getD i.val 0),
     (fun i => [-333652,7528560,444870,-3543705,-3763443,-2976260,-225496,487477,1006052,14732960].getD i.val 0),
     (fun i => [910358,5083665,-1213810,-1697430,-3090373,-1982856,-1154020,-807335,-389335,82907315].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_4 : cone1196 g_4 R_1 := by
  apply coneOf1196 100000000 (fun i => [9420485,0,1704,0,0,1,0,0,0,69652].getD i.val 0)
    [(fun i => [-37108,-77843,67981,104856,-11044,31774,-28370,8211,2756,426989].getD i.val 0),
     (fun i => [190330,-11286742,-1052871,2929200,7523606,4417361,1997302,880838,380247,23109250].getD i.val 0),
     (fun i => [-18931,48374,3338,27360,-61919,-19613,43918,-13067,4281,-190810].getD i.val 0),
     (fun i => [-4145,46786,56,-4748,-36684,45475,161,181,89,-2719].getD i.val 0),
     (fun i => [-382,-1641,-197,1330,422,858,211,-612,-368,11756].getD i.val 0),
     (fun i => [-61656,72859,-26064,114233,-147546,-26377,-61424,2122,3417,-328532].getD i.val 0),
     (fun i => [64016,-414744,6521,-18002,369864,166174,-74136,-55720,11649,-1142234].getD i.val 0),
     (fun i => [33297,799596,-53367,-310589,-456376,-309470,-259188,-182692,97150,9137056].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_5 : cone1196 g_5 R_1 := by
  apply coneOf1196 10000000000 (fun i => [942448096,0,150547,0,0,84,3,74,7,627181].getD i.val 0)
    [(fun i => [454212,-4699652,341201,2778867,2047373,1894549,-1182466,-1056899,-28249,2499459].getD i.val 0),
     (fun i => [1853473,-112718496,-10509503,29171834,75191084,44112606,20030503,8888477,3826515,236994799].getD i.val 0),
     (fun i => [-281516,-1575384,598365,-866831,1937946,618146,188588,33061,43898,2484196].getD i.val 0),
     (fun i => [12285,479133,-6,-40385,-377798,463300,3313,-277,224,-11546].getD i.val 0),
     (fun i => [266,3593,95,417,-3334,-1648,4617,-1351,444,-21560].getD i.val 0),
     (fun i => [201994,838207,200917,677668,-1181763,-331930,74677,122882,7454,2102303].getD i.val 0),
     (fun i => [2087,-7706,2196,10123,-516,3301,-45257,9332,14648,-707084].getD i.val 0),
     (fun i => [-334600,9534180,-565673,-3204418,-5846868,-3721298,-2043835,-1056847,879966,77647940].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_6 : cone1196 g_6 R_1 := by
  apply coneOf1196 100000000 (fun i => [9421111,0,700,1103,763,0,0,0,0,7419].getD i.val 0)
    [(fun i => [-188986,11273521,1047510,-2914235,-7522196,-4412959,-2001371,-888163,-380823,-23641532].getD i.val 0),
     (fun i => [453,-349801,1660,324504,129187,159678,-134263,-103238,-15438,691242].getD i.val 0),
     (fun i => [730,-40188,37676,3057,29862,15495,9146,6559,-1728,439296].getD i.val 0),
     (fun i => [-1520,50530,5659,48067,-59478,-16948,-33321,13714,5498,-177867].getD i.val 0),
     (fun i => [2655,-131378,30337,-23559,111462,49523,39879,-36146,23358,-1007808].getD i.val 0),
     (fun i => [-17153,964854,-62211,-344107,-608583,-373571,-205118,-107415,91317,7837965].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_7 : cone1196 g_7 R_1 := by
  apply coneOf1196 100000000 (fun i => [9423060,127,626,372,2583,46,2,1,4,9402].getD i.val 0)
    [(fun i => [-186985,11272817,1046519,-2923273,-7521299,-4412737,-2002217,-888560,-380902,-23593886].getD i.val 0),
     (fun i => [-10484,149450,14829,146581,-265489,-69434,17054,9465,-1616,369068].getD i.val 0),
     (fun i => [1053,-40543,30084,-22684,53993,16390,5130,8865,-1086,329270].getD i.val 0),
     (fun i => [-8738,341,1815,-12195,-13561,-12057,47500,-12180,-241,24018].getD i.val 0),
     (fun i => [-11263,124719,-38206,-82491,-68016,-61372,27922,33367,-22747,814985].getD i.val 0),
     (fun i => [-37523,424779,1743,-173968,-313078,-207918,90542,93037,37900,-1435157].getD i.val 0),
     (fun i => [-4973,916220,-66907,-319432,-520613,-344724,-218420,-113396,82126,7881960].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_8 : cone1196 g_8 R_1 := by
  apply coneOf1196 10000000000 (fun i => [942269233,0,48998,207671,376374,11375,3936167,0,0,1481430].getD i.val 0)
    [(fun i => [-1889751,112586560,10393318,-29439550,-75078077,-44104270,-20528539,-8752908,-3712522,-231590259].getD i.val 0),
     (fun i => [166277,-5702866,75348,2378359,3672192,2330595,-4926359,-19631,627155,-33451074].getD i.val 0),
     (fun i => [86663,4086352,864096,931067,-3024703,-1388236,4252715,-1336472,874618,-33270541].getD i.val 0),
     (fun i => [-9044,9316111,-1084189,-520327,-6507580,-3447744,-2352538,-1691034,692003,79004354].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_9 : cone1196 g_9 R_1 := by
  apply coneOf1196 10000000000 (fun i => [942260689,155553,54913,368805,230248,27278,5265726,75894,362,9192662].getD i.val 0)
    [(fun i => [-1859035,112698907,10412829,-29189388,-75174506,-44120068,-20350888,-8929726,-3768510,-233045896].getD i.val 0),
     (fun i => [22101,-1204723,-34958,2896605,692301,474696,349292,-1602153,23306,5883452].getD i.val 0),
     (fun i => [47293,-2624569,895749,-422680,1806519,1032956,5887,-22540,57294,4669660].getD i.val 0),
     (fun i => [-80194,4668092,548909,-2295832,-3070713,-1831888,8640427,-248589,-131780,-32263678].getD i.val 0),
     (fun i => [-20006,987801,114477,668292,-706313,-391791,38056,102579,-4751,871966].getD i.val 0),
     (fun i => [-277848,7536845,-82698,-1822804,-5293319,-3160732,109805,-262423,917624,15888285].getD i.val 0),
     (fun i => [-22492,4578347,-241489,-2533844,-2903952,-1719785,1070139,-127566,-557115,73700290].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_10 : cone1196 g_10 R_1 := by
  apply coneOf1196 10000000000 (fun i => [988726626,121923441,25752672,37997832,61955282,41860481,53567798,57579158,70919137,29642122].getD i.val 0)
    [(fun i => [9208912,33310183,-1954842,4651142,5852537,5821820,-4589707,169863,64795,-82499826].getD i.val 0),
     (fun i => [18576209,91610324,17904821,-19035727,-57936095,-32504733,-9742123,-3386745,761364,-167539974].getD i.val 0),
     (fun i => [6850678,-47241717,734791,2721863,18464972,6683354,-1134462,-7796053,1186630,-57970668].getD i.val 0),
     (fun i => [-543412,3276846,-74795,1253432,13419342,-9453632,-349145,21335,38388,4620540].getD i.val 0),
     (fun i => [-1701753,9802863,446237,-6038917,14136508,5854769,-278763,3763,1657,14491750].getD i.val 0),
     (fun i => [1354200,35854085,-364240,1910353,-594582,-85737,10991187,-1627025,-103293,-13593484].getD i.val 0),
     (fun i => [5671289,-27543513,10390491,24516089,39924145,21664209,4150751,3621914,-1815638,-48515708].getD i.val 0),
     (fun i => [12384810,-21676481,9208015,20239463,30244462,29307674,31250352,30103823,32060126,-107133800].getD i.val 0),
     (fun i => [-8654414,20111103,508161,5449720,-3271659,2785131,-2545330,-1050368,269982,75103502].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_11 : cone1196 g_11 R_1 := by
  apply coneOf1196 100000000 (fun i => [29648887,0,62,0,0,0,0,0,47,675].getD i.val 0)
    [(fun i => [17808678,-11296683,-1034765,2931834,7530719,4421062,2011292,894696,375331,23254992].getD i.val 0),
     (fun i => [772029,113672,-7178,24718,-114928,-42396,-89972,-54592,11367,122922].getD i.val 0),
     (fun i => [-1004622,-458284,-17644,76231,336344,183403,-53481,-59245,15553,134021].getD i.val 0),
     (fun i => [173615,-155238,20909,-131804,227750,61983,-13366,-3236,-2394,47251].getD i.val 0),
     (fun i => [9503,-19573,33452,42693,-14111,7447,10590,-3309,-45,350671].getD i.val 0),
     (fun i => [-15906,-33680,3617,22325,12644,15343,-66108,19575,-334,44016].getD i.val 0),
     (fun i => [-593686,541237,7073,-262755,-272504,-214851,4825,41652,64913,2456287].getD i.val 0),
     (fun i => [-404588,219140,-142112,-105959,-110643,-84342,-86397,-56668,-89191,8692269].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_12 : cone1196 g_12 R_1 := by
  apply coneOf1196 1000000000000 (fun i => [134531226064,0,0,0,0,0,0,75770,397350,0].getD i.val 0)
    [(fun i => [728182613,-1129534418,-103579376,293057172,753042697,442054134,201007661,89379539,37429172,2332138292].getD i.val 0),
     (fun i => [-230562523,-31068329,-1440738,7945820,20803557,12271651,1305498,-796264,-194256,-9493358].getD i.val 0),
     (fun i => [-22340483,27606237,1869425,-8681645,-17203553,-11250382,11806945,10029421,-1502535,-5328380].getD i.val 0),
     (fun i => [257613,3175714,202460,-1130114,-1875137,-1442896,6927358,-1903377,11304,1480622].getD i.val 0),
     (fun i => [-2798345,20053831,-2599474,13725082,-28333986,-7951520,298749,103937,200251,-10504348].getD i.val 0),
     (fun i => [-49059270,56912473,303644,-24044471,-30607062,-22449988,-3508292,966096,6756933,244411552].getD i.val 0),
     (fun i => [-8358208,29012222,-13345738,-13111308,-14927225,-11255623,-8855392,-5325440,-9234805,851742684].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_13 : cone1196 g_13 R_1 := by
  apply coneOf1196 100000000 (fun i => [19281552,0,26,0,0,4,0,0,0,307].getD i.val 0)
    [(fun i => [12477816,-11293323,-1036490,2926793,7530987,4419534,2012528,894130,379185,23391857].getD i.val 0),
     (fun i => [-203245,231826,-3620,24072,-215414,-93719,71091,74714,-16682,-25053].getD i.val 0),
     (fun i => [-32037,133701,-16831,119594,-200640,-52293,-1955,-11855,5157,-55891].getD i.val 0),
     (fun i => [7962,-26529,34382,43784,-8986,10235,538,482,-249,360351].getD i.val 0),
     (fun i => [-765,45968,31,-4106,-36297,44934,645,-83,-8,79].getD i.val 0),
     (fun i => [-391212,-84308,-2778,16904,59795,32127,4860,-1178,302,-1975].getD i.val 0),
     (fun i => [-23,-61,-8,40,24,40,-193,44,4,43].getD i.val 0),
     (fun i => [-680543,675663,25076,-311780,-351782,-269286,46835,47410,82397,1971019].getD i.val 0),
     (fun i => [-314161,373388,-128907,-146638,-212948,-144960,-104168,-71821,-56792,8446321].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid1_14 : cone1196 g_14 R_1 := by
  apply coneOf1196 10000000000 (fun i => [1985603011,0,2598,0,0,0,0,7,4948,28557].getD i.val 0)
    [(fun i => [128190338,-112941432,-10363472,29283909,75310355,44200656,20110589,8934217,3767250,233740056].getD i.val 0),
     (fun i => [-1456,32066,1,2244,-29004,-14415,57464,-17641,543,-28372].getD i.val 0),
     (fun i => [87068,-254238,346982,451851,-109080,100500,11340,936,-2141,3651222].getD i.val 0),
     (fun i => [-5913842,-1626226,10713,-102399,1462702,640522,151294,22496,-14353,173337].getD i.val 0),
     (fun i => [-2369650,876132,-190935,1305078,-1690359,-342538,-167655,-23060,40184,-774866].getD i.val 0),
     (fun i => [-1792042,3375409,21831,-236240,-2712019,-1373472,1175824,883160,-158605,1435843].getD i.val 0),
     (fun i => [-6552232,5801037,248966,-2892560,-2865850,-2299831,-32604,269188,910477,17953420].getD i.val 0),
     (fun i => [-3600996,4020599,-1297343,-1521575,-2335105,-1565614,-982884,-765329,-519216,85327983].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_1 : cone1196 g_1 R_2 := by
  apply coneOf1196 10000 (fun i => [30038507,136,5,0,175,186294,44,775,108,33230].getD i.val 0)
    [(fun i => [15671228,-11589251,-2826054,5232304,12592372,13338114,19614066,25663484,25653995,22172730].getD i.val 0),
     (fun i => [5237982,-4172496,2810579,-2857893,-17995412,6680657,5715329,6700281,7274778,-18196301].getD i.val 0),
     (fun i => [-5013,1776,9956,6333,37527,15662,5474,2934,-22378,-996].getD i.val 0),
     (fun i => [-979823,647373,-227141,-631557,-1225910,4391386,-1570191,11908,-1937082,4257529].getD i.val 0),
     (fun i => [-42447,31384,-6731,-2315,-55564,-8059,276487,-47412,-148487,32050].getD i.val 0),
     (fun i => [-59247,21806,46,-7446,9203,-20410,3160,203987,23854,-9247].getD i.val 0),
     (fun i => [-14502,12039,-622,-8642,37121,11512,18612,-35802,74352,-24384].getD i.val 0),
     (fun i => [58327,-43821,158026,-154374,-224984,-490332,112895,-153338,608218,2046677].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_2 : cone1196 g_2 R_2 := by
  apply coneOf1196 100 (fun i => [283098,0,0,0,0,0,0,0,0,0].getD i.val 0)
    [(fun i => [1485601,-1153573,-284850,526958,1283817,1325496,1956556,2559755,2558126,2233213].getD i.val 0),
     (fun i => [491705,-428234,278673,-279458,-1780136,690114,593841,684330,757983,-1803185].getD i.val 0),
     (fun i => [68019,15780,-419,-3290,3453,-3192,-25607,-30411,-33359,7433].getD i.val 0),
     (fun i => [-87384,76831,-11739,-46304,-55859,454782,-130564,-93304,-171526,355146].getD i.val 0),
     (fun i => [925,-10400,-3178,-39721,-125008,-87752,21763,74887,26317,294752].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_3 : cone1196 g_3 R_2 := by
  apply coneOf1196 100 (fun i => [133735,0,0,0,86,0,0,0,0,0].getD i.val 0)
    [(fun i => [231354,-1110556,-308525,549782,1437600,1264409,1894773,2487496,2479236,2382631].getD i.val 0),
     (fun i => [-2800,5255,3731,51517,153755,73801,-11250,-91668,-15166,-384821].getD i.val 0),
     (fun i => [-189437,-527881,252591,-230772,-1656627,806884,763675,904994,979693,-1602463].getD i.val 0),
     (fun i => [-2639,-2403,3520,-7977,39467,206,2740,7991,3401,1682].getD i.val 0),
     (fun i => [7425,93341,-9902,-33142,-10165,438622,-157244,-141398,-206370,240312].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_4 : cone1196 g_4 R_2 := by
  apply coneOf1196 10000 (fun i => [13100620,0,0,0,9987,0,0,0,0,0].getD i.val 0)
    [(fun i => [-1882247,-11119793,-3076395,5480120,14213496,12690489,18967674,24913292,24817816,23835204].getD i.val 0),
     (fun i => [-136275,57220,47748,324466,1497151,777692,-123879,-745395,-167117,-2973579].getD i.val 0),
     (fun i => [1145532,-5246051,2538037,-2327961,-16671031,7986473,7583961,8995665,9728635,-16035034].getD i.val 0),
     (fun i => [109201,-96926,110460,-255720,1137113,-128545,124103,326348,156984,171750].getD i.val 0),
     (fun i => [188617,929572,-60172,-533673,88323,4395430,-1581464,-1154884,-2077370,3310667].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_5 : cone1196 g_5 R_2 := by
  apply coneOf1196 100 (fun i => [148949,0,0,0,224,0,0,0,0,706].getD i.val 0)
    [(fun i => [-3160,-632,5309,3814,11961,2002,-393,-6183,-1217,5781].getD i.val 0),
     (fun i => [-395112,-1105033,-311513,549937,1440310,1254417,1886221,2477366,2468158,2401750].getD i.val 0),
     (fun i => [6983,-17774,12630,-43917,-23022,-66452,25246,39004,34164,296770].getD i.val 0),
     (fun i => [418184,-539530,249700,-222001,-1642301,819047,786050,932833,1008865,-1564157].getD i.val 0),
     (fun i => [18480,-85340,6667,57750,-46098,-445946,147981,148281,193555,-270646].getD i.val 0),
     (fun i => [59611,17867,-2046,51755,-228041,6348,-26985,-54508,-37427,177098].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_6 : cone1196 g_6 R_2 := by
  apply coneOf1196 1 (fun i => [1303,0,0,0,1,0,0,0,0,0].getD i.val 0)
    [(fun i => [-41,-178,1204,814,1915,302,-86,-1699,-199,3349].getD i.val 0),
     (fun i => [-9471,-111485,-30685,54628,141150,126819,190070,249470,248669,237787].getD i.val 0),
     (fun i => [64,-1085,652,-3651,19313,631,1525,3421,1990,-9062].getD i.val 0),
     (fun i => [-9939,-51805,25512,-23354,-167478,80289,74904,88540,96050,-161261].getD i.val 0),
     (fun i => [13215,-9182,1256,4888,-178,-43529,15622,15155,20429,-28670].getD i.val 0),
     (fun i => [2167,-1604,517,-5390,-6391,-7058,2566,5654,3411,32983].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_7 : cone1196 g_7 R_2 := by
  apply coneOf1196 10000 (fun i => [12865749,594,11,99,25635,9,992,904,905,116].getD i.val 0)
    [(fun i => [74055,865288,-142862,-547448,827423,4456627,-1430582,-1450011,-1884529,1663541].getD i.val 0),
     (fun i => [1081578,11149309,3071667,-5464118,-14158469,-12642019,-18999261,-24934476,-24860640,-23738968].getD i.val 0),
     (fun i => [4468,164362,-117802,369190,-1535368,223165,-229097,-335959,-293920,-28832].getD i.val 0),
     (fun i => [7211,1600,124950,107788,112292,63757,-34045,-173110,-58443,390152].getD i.val 0),
     (fun i => [-203023,-5198699,2545147,-2343117,-16668054,8047242,7520955,8896480,9647446,-16212282].getD i.val 0),
     (fun i => [-6572,-70025,935,-417216,-1655204,-528630,118254,286400,158984,4028484].getD i.val 0),
     (fun i => [8570,114110,5186,2668,302,1083,-183355,152933,339630,144].getD i.val 0),
     (fun i => [-2555,-26174,-6156,-6646,-4,3058,44673,-375936,259929,85].getD i.val 0),
     (fun i => [142165,-216153,-4383,928,412,-3081,-356341,538,3657,2149].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_8 : cone1196 g_8 R_2 := by
  apply coneOf1196 10000 (fun i => [12886910,449,11,32,79662,9,16202,3078,992,1040].getD i.val 0)
    [(fun i => [35661,884000,-114363,-110285,1223728,4490778,-1464311,-1680322,-1940302,-538413].getD i.val 0),
     (fun i => [1187175,11142761,3071275,-5490780,-14112000,-12659384,-18991087,-24907780,-24846358,-23648873].getD i.val 0),
     (fun i => [-7139,89434,-38180,130801,-538182,28354,87595,-115692,-172870,-15767].getD i.val 0),
     (fun i => [49515,38774,157773,96326,111871,51771,225315,-316000,-158745,691946].getD i.val 0),
     (fun i => [-13951,-5208443,2544909,-2329748,-16742876,8018495,7534065,8909075,9670079,-16258050].getD i.val 0),
     (fun i => [-150194,132997,14512,-660,33508,-4515,44229,533241,-289753,7047].getD i.val 0),
     (fun i => [54885,-185704,-4672,0,0,-3821,0,37670,-440732,0].getD i.val 0),
     (fun i => [-3439,-19220,6178,15473,-11080,1678,-121813,49996,37918,2046].getD i.val 0),
     (fun i => [-66337,-19869,-117964,-594082,-1961816,216220,-720268,368920,92827,4593268].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_9 : cone1196 g_9 R_2 := by
  apply coneOf1196 100 (fun i => [128666,0,0,242,217,0,131,208,0,2037].getD i.val 0)
    [(fun i => [108663,1114841,305993,-549422,-1410495,-1269520,-1899394,-2492500,-2486523,-2340529].getD i.val 0),
     (fun i => [-128,-3076,1684,-6682,43383,-324,4527,4849,5806,-25595].getD i.val 0),
     (fun i => [-19034,-518529,253924,-235492,-1685611,797353,753461,892303,962863,-1619781].getD i.val 0),
     (fun i => [-9200,-89422,9967,15451,-72073,-447308,153472,158841,202420,-48980].getD i.val 0),
     (fun i => [-1541,4059,-24551,3396,-22439,232,1086,9229,2852,-172300].getD i.val 0),
     (fun i => [-576,-6602,-435,14,-80,812,10952,-45284,14311,-28].getD i.val 0),
     (fun i => [-2801,-6534,-28482,-76693,-68029,-13983,20028,32242,27878,196986].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_10 : cone1196 g_10 R_2 := by
  apply coneOf1196 100 (fun i => [134454,0,0,8232,23205,12286,6653,7657,61174,0].getD i.val 0)
    [(fun i => [-18189,-6651,-17805,136546,-569030,9807,-23838,-31515,-344148,157978].getD i.val 0),
     (fun i => [-204826,-1103229,-258625,562442,1278407,1325159,1961021,2559846,2449846,1951293].getD i.val 0),
     (fun i => [-17178,109041,-19367,-11810,-42989,297242,-193653,-227373,169300,130024].getD i.val 0),
     (fun i => [211452,-422265,274043,-205895,-1637693,811298,617782,694482,988964,-1756569].getD i.val 0),
     (fun i => [-2500,67065,-2930,-5099,-19518,-1638,105387,18102,-1611,10345].getD i.val 0),
     (fun i => [-472,22886,-567,-1646,-7386,-1462,-56199,130651,-1178,241].getD i.val 0),
     (fun i => [-7905,66221,-7646,39378,-242184,-334761,-125947,-158681,939540,57070].getD i.val 0),
     (fun i => [-133928,-322933,-127615,-333555,-711866,-148663,85188,148522,-108686,1209629].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_11 : cone1196 g_11 R_2 := by
  apply coneOf1196 1 (fun i => [3679,0,0,0,0,0,0,0,0,0].getD i.val 0)
    [(fun i => [184096,-117160,-27161,51409,120244,135525,198076,258625,258921,214278].getD i.val 0),
     (fun i => [61531,-37408,29159,-30285,-183530,62805,50205,56330,63800,-190967].getD i.val 0),
     (fun i => [-10634,6616,-1179,-5175,-8105,45768,-11324,-6791,-14891,39597].getD i.val 0),
     (fun i => [-15493,-5756,-27,-2248,-11618,-7293,9574,15119,12498,20206].getD i.val 0),
     (fun i => [6368,1359,-206,-1886,-4279,-4200,-2068,-601,-2670,12485].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_12 : cone1196 g_12 R_2 := by
  apply coneOf1196 1 (fun i => [1882,0,0,0,0,0,0,0,0,0].getD i.val 0)
    [(fun i => [88184,-112538,-30142,54396,139328,127709,191643,251219,250702,233503].getD i.val 0),
     (fun i => [21909,-49902,26059,-24538,-169475,76780,71422,84015,91544,-166801].getD i.val 0),
     (fun i => [16090,3752,-187,-1934,-2575,7410,-6177,-5393,-8120,10206].getD i.val 0),
     (fun i => [-30699,5913,-1224,-3057,-2115,46029,-10107,-6279,-13370,29563].getD i.val 0),
     (fun i => [-3084,-1466,-348,-4527,-14609,-9941,2934,10243,3587,34709].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_13 : cone1196 g_13 R_2 := by
  apply coneOf1196 1 (fun i => [2645,0,0,0,0,0,0,0,0,0].getD i.val 0)
    [(fun i => [136508,-115236,-28551,52748,128775,132503,195447,255746,255573,223794].getD i.val 0),
     (fun i => [52196,-43056,27802,-27831,-177715,69341,59776,68938,76325,-179793].getD i.val 0),
     (fun i => [-7386,7997,-1128,-4581,-5272,45090,-13584,-10082,-17849,34331].getD i.val 0),
     (fun i => [-11911,-2633,92,279,-1475,441,4269,5331,5559,66].getD i.val 0),
     (fun i => [1507,-723,-339,-4134,-12716,-8867,1553,7094,1972,30499].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid2_14 : cone1196 g_14 R_2 := by
  apply coneOf1196 1 (fun i => [2761,0,0,0,0,0,0,0,0,0].getD i.val 0)
    [(fun i => [143743,-115237,-28543,52705,128623,132577,195440,255778,255560,223950].getD i.val 0),
     (fun i => [49832,-42984,27809,-27894,-177867,69402,59648,68817,76140,-179582].getD i.val 0),
     (fun i => [12014,2808,16,538,3915,780,-4654,-6918,-6013,-6717].getD i.val 0),
     (fun i => [-5436,8388,-1169,-4701,-5262,44692,-14180,-10626,-18644,35183].getD i.val 0),
     (fun i => [7329,559,-341,-4095,-11563,-9258,-473,4295,-748,28825].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_1 : cone1196 g_1 R_3 := by
  apply coneOf1196 100 (fun i => [183118,0,0,2,0,47,0,182,63,166].getD i.val 0)
    [(fun i => [1130807,-640352,-577870,537476,1207505,1679987,2088294,2398999,2415668,2401964].getD i.val 0),
     (fun i => [24000,9830,-1847,-221,701,-3033,-18306,-2827,3698,978].getD i.val 0),
     (fun i => [443658,-407941,720970,-33898,-438554,-867784,-93379,442782,351966,435588].getD i.val 0),
     (fun i => [-2422,1088,9767,713,-691,30477,-15425,-2324,6455,764].getD i.val 0),
     (fun i => [7376,-23243,49856,-106856,322071,-30906,-29459,-29666,11003,16217].getD i.val 0),
     (fun i => [15011,-4933,-19146,-33136,-54197,51245,38126,47669,26513,-15678].getD i.val 0),
     (fun i => [-8730,6799,1609,181,2759,-7300,-16629,73980,-11923,-628].getD i.val 0),
     (fun i => [-2196,1311,-504,-819,-1566,-1044,-2035,-2807,-1101,20899].getD i.val 0),
     (fun i => [4950,-2239,505,243,473,6786,4034,1286,-34179,3486].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_2 : cone1196 g_2 R_3 := by
  apply coneOf1196 100 (fun i => [174678,0,0,3,0,49,0,171,67,144].getD i.val 0)
    [(fun i => [1077665,-636908,-583895,537850,1210755,1687051,2088780,2395166,2412288,2398073].getD i.val 0),
     (fun i => [5,2230,9372,734,-439,29117,-17325,-1384,6084,1231].getD i.val 0),
     (fun i => [398322,-412935,715959,-29202,-429403,-853981,-76460,462186,371159,454930].getD i.val 0),
     (fun i => [-105529,-16534,13920,10715,10816,-10180,15783,29459,31446,42208].getD i.val 0),
     (fun i => [-2055,-25138,51014,-106283,322077,-31509,-27416,-25909,14498,20020].getD i.val 0),
     (fun i => [-12911,-9411,-15413,-31573,-53017,50780,42602,57696,37496,-2775].getD i.val 0),
     (fun i => [27,699,-235,-250,-410,-524,-1145,-132,-1289,6681].getD i.val 0),
     (fun i => [-28,4800,-1284,-356,-350,-9210,-8400,-1541,37162,-1861].getD i.val 0),
     (fun i => [200,-6676,-618,-567,-3521,7492,15070,-64126,14212,11878].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_3 : cone1196 g_3 R_3 := by
  apply coneOf1196 100 (fun i => [116056,0,0,0,0,0,0,56,10,32].getD i.val 0)
    [(fun i => [-26171,2553,-6391,247,-654,8974,3248,170,-558,79].getD i.val 0),
     (fun i => [426737,-606472,-632451,538784,1237313,1742481,2089354,2357170,2380439,2360535].getD i.val 0),
     (fun i => [477001,456980,-673972,-7470,339689,734702,-69358,-627995,-539467,-622378].getD i.val 0),
     (fun i => [11401,-9076,-14368,-33048,-53920,48122,40558,53409,37531,-14179].getD i.val 0),
     (fun i => [37736,20798,-42149,105486,-328364,22095,25046,30297,-12357,-17399].getD i.val 0),
     (fun i => [-281,7041,460,881,4665,-9458,-15675,76922,-17098,-21532].getD i.val 0),
     (fun i => [-98,6287,-213,-303,-451,-6932,-12987,-1132,43391,98].getD i.val 0),
     (fun i => [156,744,-188,-305,-481,-429,-1301,599,-1823,7069].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_4 : cone1196 g_4 R_3 := by
  apply coneOf1196 1 (fun i => [933,0,0,0,0,0,31,0,18,51].getD i.val 0)
    [(fun i => [4061,21,-35,335,6,-120,-4,244,-165,91].getD i.val 0),
     (fun i => [-4199,2452,-4881,10489,-32438,1334,10604,2684,-5568,-5099].getD i.val 0),
     (fun i => [-21568,-61593,-61758,53910,123020,172685,205130,237014,237326,231779].getD i.val 0),
     (fun i => [-133,44358,-68718,332,36913,77202,-2973,-57780,-48505,-57165].getD i.val 0),
     (fun i => [1094,-688,-1296,-2926,-4448,4801,4933,6891,-674,-708].getD i.val 0),
     (fun i => [48,659,-130,-122,-400,-525,-1199,761,3303,807].getD i.val 0),
     (fun i => [203,-585,-53,-171,-532,929,1581,-5747,3296,-441].getD i.val 0),
     (fun i => [46,379,-232,-237,-652,83,-320,-2526,-2996,8822].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_5 : cone1196 g_5 R_3 := by
  apply coneOf1196 10000 (fun i => [9876884,0,0,0,0,0,0,455,129,258].getD i.val 0)
    [(fun i => [-2113,68894,-6352,-10667,7606,-65508,-137255,645345,-158974,-33831].getD i.val 0),
     (fun i => [-3422466,-6150081,-6194488,5383776,12320872,17282866,20901297,23686406,23901840,23713553].getD i.val 0),
     (fun i => [-1022631,4451511,-6849884,11908,3681472,7662098,-307557,-5851749,-4947246,-5784554].getD i.val 0),
     (fun i => [146911,-75402,-185826,-347987,-528879,536422,428238,297350,372555,199942].getD i.val 0),
     (fun i => [880397,251685,-554745,1073137,-3169431,441656,327295,310291,-96284,-159575].getD i.val 0),
     (fun i => [-1623,13922,4136,2460,5843,-24734,-35187,45796,372779,-326646].getD i.val 0),
     (fun i => [3085,73984,-6368,-6351,-11106,-72655,-147326,-62901,238347,324324].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_6 : cone1196 g_6 R_3 := by
  apply coneOf1196 10000 (fun i => [10056284,0,0,10,0,1103,0,1017,531,924].getD i.val 0)
    [(fun i => [11878,40308,-10405,-8911,9458,-55557,-71394,586306,-93627,-218137].getD i.val 0),
     (fun i => [-3707881,-6137385,-6216593,5386506,12320203,17305160,20900312,23672662,23887273,23690762].getD i.val 0),
     (fun i => [-1630443,4469574,-6836845,2839,3626046,7615944,-366333,-5916847,-5015199,-5854419].getD i.val 0),
     (fun i => [74413,-243228,491485,-1059060,3229893,-348154,-256321,-268397,142270,196918].getD i.val 0),
     (fun i => [67794,-30695,-111978,-6076,4629,-316842,215152,-45150,54834,-107002].getD i.val 0),
     (fun i => [11442,60519,943,-2418,-3888,-53537,-128845,-11177,433074,-16531].getD i.val 0),
     (fun i => [107415,71467,180753,349234,585044,-501648,-413460,-270887,-349968,-274868].getD i.val 0),
     (fun i => [29896,64795,-36961,-8222,-5787,-139795,-86855,76326,-139859,511735].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_7 : cone1196 g_7 R_3 := by
  apply coneOf1196 100 (fun i => [98645,0,0,3,0,424,0,18,0,14].getD i.val 0)
    [(fun i => [-2452,2066,-13564,-5113,-2827,-38457,14010,17580,8983,10364].getD i.val 0),
     (fun i => [-365845,-616871,-616754,538291,1230562,1724776,2090379,2370915,2392005,2372918].getD i.val 0),
     (fun i => [3413,7456,2744,312,1109,3156,-19500,36883,-23772,30551].getD i.val 0),
     (fun i => [6191,-26835,59917,-107978,313485,11060,-35388,-25882,9724,16503].getD i.val 0),
     (fun i => [-4620,-6471,-7645,-33896,-66712,97855,26396,32702,26322,25421].getD i.val 0),
     (fun i => [-3974,-442345,687389,-2433,-374268,-775255,22651,575840,485083,569287].getD i.val 0),
     (fun i => [41,742,-944,-163,-1614,-1873,-234,-44310,-1032,51742].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_8 : cone1196 g_8 R_3 := by
  apply coneOf1196 100 (fun i => [98429,0,0,2,0,373,342,0,0,0].getD i.val 0)
    [(fun i => [-7364,-4931,-25280,-27346,-45197,26220,-19888,49707,41281,39308].getD i.val 0),
     (fun i => [-351481,-617745,-614322,539079,1228933,1725381,2091784,2372315,2393909,2374572].getD i.val 0),
     (fun i => [3775,-25344,49831,-105875,321981,-31114,-36423,-25498,16526,22318].getD i.val 0),
     (fun i => [838,-2325,11205,335,-2127,44652,-17752,-5655,-5714,-4602].getD i.val 0),
     (fun i => [-84243,-440548,689822,-5648,-375615,-777681,16722,568530,477953,562101].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_9 : cone1196 g_9 R_3 := by
  apply coneOf1196 100 (fun i => [96413,0,0,308,713,373,627,36,0,0].getD i.val 0)
    [(fun i => [-307632,-617397,-614632,540288,1228079,1724648,2091187,2372361,2392587,2373137].getD i.val 0),
     (fun i => [585,-3511,13193,-14,-23,46238,-5152,-27144,-4554,-3266].getD i.val 0),
     (fun i => [623,19703,-46071,105385,-327173,61745,18171,-9835,-4845,-9840].getD i.val 0),
     (fun i => [-61953,-441546,689103,-6160,-374936,-773434,19674,568841,481867,565916].getD i.val 0),
     (fun i => [-805,-1161,-2783,-34,-8,6490,-39627,18943,6259,6114].getD i.val 0),
     (fun i => [-4916,-9130,-11760,277,450,-17573,-17787,-84239,38233,37878].getD i.val 0),
     (fun i => [-9012,-9336,-40560,-65906,-105875,78652,70676,60344,70097,67480].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_10 : cone1196 g_10 R_3 := by
  apply coneOf1196 100 (fun i => [95053,0,0,769,969,348,834,48,29,0].getD i.val 0)
    [(fun i => [-269864,-617214,-614611,540850,1225203,1724698,2091269,2372632,2392964,2374592].getD i.val 0),
     (fun i => [-3707,-26019,41291,-140783,341651,-46792,371,32086,27697,32623].getD i.val 0),
     (fun i => [4384,9982,10191,-357,-744,11098,20514,90014,-38974,-38580].getD i.val 0),
     (fun i => [-64122,-441105,689499,-3079,-376477,-774739,18556,567252,480282,564205].getD i.val 0),
     (fun i => [-1074,1272,-13056,-56,-103,-30431,-31005,33621,10726,9456].getD i.val 0),
     (fun i => [-388,-3250,5812,-34,-66,39050,-51056,9728,2759,3419].getD i.val 0),
     (fun i => [-6489,-7130,-36787,-49259,-110136,70951,61258,48444,60135,57102].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_11 : cone1196 g_11 R_3 := by
  apply coneOf1196 100 (fun i => [217123,0,0,8,0,72,0,241,91,199].getD i.val 0)
    [(fun i => [1264552,-653793,-553095,535746,1193052,1649827,2083661,2412534,2425749,2415207].getD i.val 0),
     (fun i => [43,-678,8014,728,-402,27782,-9347,-1896,-12111,1729].getD i.val 0),
     (fun i => [636494,-385952,740360,-52992,-476250,-924244,-164540,361043,269888,354264].getD i.val 0),
     (fun i => [-72911,-19475,14459,-1701,-864,-3429,21700,40271,37865,36776].getD i.val 0),
     (fun i => [27445,-17357,44961,-107753,322343,-25683,-35482,-40357,-111,5251].getD i.val 0),
     (fun i => [11306,-3348,-19386,-32593,-54054,51324,35124,48483,30300,-10404].getD i.val 0),
     (fun i => [-279,6123,976,569,3223,-5623,-14365,59075,-15587,-8665].getD i.val 0),
     (fun i => [-50,6332,2892,35,-419,3049,-17250,-1556,39962,1219].getD i.val 0),
     (fun i => [34,1639,-634,-602,-1012,-1370,-2573,-987,-4309,17728].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_12 : cone1196 g_12 R_3 := by
  apply coneOf1196 1 (fun i => [1379,0,0,0,0,0,0,1,0,1].getD i.val 0)
    [(fun i => [-46484,2681,-9054,2094,210,13257,6526,5627,2381,1172].getD i.val 0),
     (fun i => [-600,836,1515,3082,5236,-4866,-3997,-4461,-3495,1316].getD i.val 0),
     (fun i => [64346,-60718,-63076,53848,123779,174006,208805,235602,238038,236076].getD i.val 0),
     (fun i => [-103,-640,-46,-44,-351,843,1427,-7211,1582,2001].getD i.val 0),
     (fun i => [0,158,1002,87,-26,3170,-1681,-12,78,8].getD i.val 0),
     (fun i => [-33311,-45521,66964,871,-34434,-72867,7216,63140,53937,62124].getD i.val 0),
     (fun i => [-4181,-2260,4270,-10547,32183,-1937,-2140,-1933,1654,2052].getD i.val 0),
     (fun i => [0,567,-31,-28,-36,-687,-1154,-98,4091,-152].getD i.val 0),
     (fun i => [5,84,-24,-33,-53,-46,-143,60,-166,750].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_13 : cone1196 g_13 R_3 := by
  apply coneOf1196 100 (fun i => [158560,0,0,2,0,44,0,153,60,130].getD i.val 0)
    [(fun i => [949776,-633174,-590245,537726,1214916,1694664,2089301,2391124,2408796,2393835].getD i.val 0),
     (fun i => [16,1910,9560,798,-338,29951,-16904,-597,3362,675].getD i.val 0),
     (fun i => [369453,-418474,710695,-25272,-417606,-838759,-58072,483799,392333,475867].getD i.val 0),
     (fun i => [-157932,-23742,24113,17349,34664,-22971,16411,13472,40599,54525].getD i.val 0),
     (fun i => [22880,-21174,48140,-107782,321087,-30206,-31842,-33427,6573,11285].getD i.val 0),
     (fun i => [-20881,-10979,-13106,-28910,-47530,47545,42594,48483,39264,-2768].getD i.val 0),
     (fun i => [-2066,6201,552,400,3466,-7677,-13973,68549,-14840,-14292].getD i.val 0),
     (fun i => [18,-187,58,70,114,124,314,-39,331,-1763].getD i.val 0),
     (fun i => [-26,5062,-785,-309,-326,-7862,-9628,-952,38030,-2131].getD i.val 0)]
  unfold checks1196
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma valid3_14 : cone1196 g_14 R_3 := by
  apply coneOf1196 100 (fun i => [161573,0,0,2,0,47,0,163,64,138].getD i.val 0)
    [(fun i => [968757,-634443,-588108,537630,1213652,1692172,2089158,2392665,2410014,2395285].getD i.val 0),
     (fun i => [25,1926,9470,779,-366,29672,-16818,-918,3834,756].getD i.val 0),
     (fun i => [389958,-416588,712452,-26976,-421239,-843751,-64284,476830,385161,468732].getD i.val 0),
     (fun i => [-147081,-22691,25550,19939,37679,-27752,12136,6103,36360,52168].getD i.val 0),
     (fun i => [22298,-21090,47965,-107765,321099,-30073,-31838,-33535,6541,11355].getD i.val 0),
     (fun i => [-25408,-11969,-11798,-27529,-45317,45619,42852,44829,40423,-440].getD i.val 0),
     (fun i => [-2373,5712,621,271,3084,-6739,-13021,65088,-12974,-14357].getD i.val 0),
     (fun i => [-22,4956,-860,-315,-338,-7988,-9301,-1229,37629,-2070].getD i.val 0)]
  unfold checks1196
  decide +kernel
theorem matrixValid0 : cones1200 R_0 := by
  intro t
  fin_cases t
  · exact valid0_1
  · exact valid0_2
  · exact valid0_3
  · exact valid0_4
  · exact valid0_5
  · exact valid0_6
  · exact valid0_7
  · exact valid0_8
  · exact valid0_9
  · exact valid0_10
  · exact valid0_11
  · exact valid0_12
  · exact valid0_13
  · exact valid0_14
theorem matrixValid1 : cones1200 R_1 := by
  intro t
  fin_cases t
  · exact valid1_1
  · exact valid1_2
  · exact valid1_3
  · exact valid1_4
  · exact valid1_5
  · exact valid1_6
  · exact valid1_7
  · exact valid1_8
  · exact valid1_9
  · exact valid1_10
  · exact valid1_11
  · exact valid1_12
  · exact valid1_13
  · exact valid1_14
theorem matrixValid2 : cones1200 R_2 := by
  intro t
  fin_cases t
  · exact valid2_1
  · exact valid2_2
  · exact valid2_3
  · exact valid2_4
  · exact valid2_5
  · exact valid2_6
  · exact valid2_7
  · exact valid2_8
  · exact valid2_9
  · exact valid2_10
  · exact valid2_11
  · exact valid2_12
  · exact valid2_13
  · exact valid2_14
theorem matrixValid3 : cones1200 R_3 := by
  intro t
  fin_cases t
  · exact valid3_1
  · exact valid3_2
  · exact valid3_3
  · exact valid3_4
  · exact valid3_5
  · exact valid3_6
  · exact valid3_7
  · exact valid3_8
  · exact valid3_9
  · exact valid3_10
  · exact valid3_11
  · exact valid3_12
  · exact valid3_13
  · exact valid3_14
theorem valid1200 (m : Fin 4) : cones1200 (matrix1200 m) := by
  fin_cases m
  · exact matrixValid0
  · exact matrixValid1
  · exact matrixValid2
  · exact matrixValid3
end Gap

open Finset
namespace Gap

def clip1201 (j : ℕ) : IX := ⟨min (j-1) 9,by omega⟩
def mass1201 (j : ℕ) := if 10 < j then 2*j else j
def charge1201 (t : Fin 14) (j : ℕ) : ℤ :=
  (mass1201 j : ℤ) * test1200 t (clip1201 j)

def covers1201 (j : ℕ) : Prop :=
  let b := big953 j
  let p := pair953 j
  let u := extra953 j
  let w := wt944 j
  let m := middle953 j
  let q := charge1201
  7938000*(3*(b+2*p:ℤ)-2*j) ≤ 2*q 10 j ∧
  7938000*(2*(b+p:ℤ)-j) ≤ q 11 j ∧
  7938000*(250*(w:ℤ)-500*j-17*p) ≤ 500*q 0 j ∧
  7938000*(50*(b:ℤ)+56*p+100*w+50*u-225*j) ≤ 225*q 1 j ∧
  7938000*(10*(b:ℤ)+11*p+10*w+10*m-25*j) ≤ 25*q 12 j ∧
  7938000*(2*(b:ℤ)+2*p+3*w+m+2*u-7*j) ≤ 7*q 13 j ∧
  7938000*((tri944 j:ℤ)-6*j) ≤ 6*q 2 j ∧
  ∀ k : Fin 11, 4 ≤ k.val → 7938000*((stage953 k.val j:ℤ)-j) ≤ q ⟨k.val-1,by omega⟩ j

set_option maxHeartbeats 1500000 in
lemma chargeBound1201 (j : ℕ) : covers1201 j := by
  by_cases small : j ≤ 10
  · have h : ∀ i : Fin 11, covers1201 i.val := by
      unfold covers1201
      decide +kernel
    exact h ⟨j,by omega⟩
  have eq : clip1201 j = 9 := Fin.ext (by simp [clip1201];omega)
  simp only [covers1201,charge1201,eq,mass1201,if_pos (show 10 < j by omega)]
  simp [big953,pair953,extra953,middle953,wt944,tri944,
    show 3 ≤ j by omega,show 6 ≤ j by omega,show 10 ≤ j by omega,show ¬ j ≤ 9 by omega,
    show j ≠ 2 by omega,show j ≠ 5 by omega,show j ≠ 8 by omega,show j ≠ 9 by omega,
    show ¬j ≤ 1 by omega,show ¬j ≤ 2 by omega,show ¬j < 6 by omega]
  norm_num [test1200,g_1,g_2,g_3,g_11,g_12,g_13,g_14,List.getD]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro k hk
  fin_cases k <;> norm_num [stage953,test1200,g_4,g_5,g_6,g_7,g_8,g_9,g_10,List.getD] at * <;>
    split_ifs <;> omega

end Gap

open Finset
namespace Gap

lemma budget1202 {n : ℕ} (f : Fin n → ℕ) (total : (∑ x, f x)=n)
    (low : ∀ t, (∑ x, charge1201 t (f x)) < 0)
    (high : ∀ k > 10, (∑ x, stage953 k (f x)) < n) : budget953 f := by
  have a := fun x => chargeBound1201 (f x)
  unfold budget953
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 10
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 11
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.1
    simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 0
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 1
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 12
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.1
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 13
    omega
  · have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.2.1
    simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low 2
    omega
  · intro k hk
    by_cases b : 10 < k
    · exact high k b
    have h := sum_le_sum (s:=univ) fun x _ => (a x).2.2.2.2.2.2.2 ⟨k,by omega⟩ hk
    simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,total] at h
    have := low ⟨k-1,by omega⟩
    omega

end Gap

open Finset
namespace Gap

variable {n : ℕ}

noncomputable def hist1203 (f : Fin n → ℕ) (i : IX) : ℝ :=
  ∑ x, if clip1201 (f x)=i then (mass1201 (f x):ℝ) else 0

lemma count1203 (f : Fin n → ℕ) (g : IX → ℝ) :
    (∑ i, hist1203 f i * g i) = ∑ x, (mass1201 (f x):ℝ) * g (clip1201 (f x)) := by
  simp only [hist1203,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

noncomputable def aug1203 (M : Mat1195) : Score1181 := fun i j =>
  (mass1201 i : ℝ) * mass1201 j * M (clip1201 i) (clip1201 j)

lemma test1203 (f : Fin n → ℕ) (M : Mat1195) (c : cones1200 M)
    (t : Fin 14) (no : 0 ≤ ∑ x, charge1201 t (f x)) :
    0 ≤ ∑ x, ∑ y, aug1203 M (f x) (f y) := by
  have pos (i) : 0 ≤ hist1203 f i :=
    sum_nonneg fun x _ => by split <;> positivity
  have h : 0 ≤ dot1195 (hist1203 f) (test1200 t) := by
    unfold dot1195
    rw [count1203]
    unfold charge1201 at no
    exact_mod_cast no
  have z := c t _ pos h
  simp only [form1195,mul_assoc,← mul_sum] at z
  rw [count1203] at z
  simp_rw [count1203] at z
  simpa only [aug1203,mul_assoc,mul_sum] using z

end Gap

open Finset
namespace Gap

noncomputable def fee1204 (A : ℝ) := A * (143/39916800:ℝ)
noncomputable def score1204 (M : Mat1195) : Score1181 := fun i j =>
  if 10 < i ∨ 10 < j then 0 else (i:ℝ) * j * M (clip1201 i) (clip1201 j)

lemma tail1204 (i : ℕ) (A : ℝ) (ha : 0 ≤ A) (hi : 10 < i) :
    4*i*A ≤ fee1204 A * falling482 11 i / 2 := by
  have t := tail482 i
  rw [if_pos hi] at t
  have u : (11:ℝ) ≤ i := by exact_mod_cast hi
  have w : 8*(i:ℝ) ≤ 143/39916800 * falling482 11 i := by nlinarith
  unfold fee1204
  linarith [mul_le_mul_of_nonneg_right w ha]

lemma error1204 (M : Mat1195) (A : ℝ) (ha : 0 ≤ A)
    (bound : ∀ i j, |(M i j:ℝ)| ≤ A) (i j : ℕ) :
    aug1203 M i j ≤ score1204 M i j +
      fee1204 A * falling482 11 i / 2 * j + fee1204 A * falling482 11 j / 2 * i := by
  have hp (k) : 0 ≤ fee1204 A * falling482 11 k / 2 := by
    unfold fee1204 falling482
    positivity
  have mass (k) : (mass1201 k:ℝ) ≤ 2*k := by
    unfold mass1201
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  have z : aug1203 M i j ≤ 2*i*(2*j)*A := by
    unfold aug1203
    exact (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (bound _ _))
      (by positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mass i) (mass j) (by positivity) (by positivity)) ha)
  unfold score1204
  split
  next b =>
    rcases b with h|h
    · linarith [mul_le_mul_of_nonneg_right (tail1204 i A ha h) (Nat.cast_nonneg (α:=ℝ) j),
        mul_nonneg (hp j) (Nat.cast_nonneg (α:=ℝ) i)]
    · linarith [mul_le_mul_of_nonneg_right (tail1204 j A ha h) (Nat.cast_nonneg (α:=ℝ) i),
        mul_nonneg (hp i) (Nat.cast_nonneg (α:=ℝ) j)]
  next b =>
    simp only [aug1203,mass1201,if_neg (not_or.mp b).1,if_neg (not_or.mp b).2]
    exact (le_add_of_nonneg_right (mul_nonneg (hp i) (by positivity))).trans
      (le_add_of_nonneg_right (mul_nonneg (hp j) (by positivity)))

end Gap

open Finset
namespace Gap

variable {n : ℕ} [NeZero n]

lemma translate1205 (f : Fin n → ℕ) (F : Score1181) (h : ℝ) :
    pair1182 f (fun _ x y => F x y + h*falling482 11 x) =
    (∑ x, ∑ y, F (f x) (f y)) + (∑ x, h*falling482 11 (f x)) * n := by
  unfold pair1182
  rw [sum_comm]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [mul_comm (n:ℝ)]
  congr 1
  exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft x) fun y => F (f x) (f y)

lemma paid1205 (f : Fin n → ℕ) (total : (∑ x, f x)=n)
    (M : Mat1195) (A : ℝ) (ha : 0 ≤ A) (bound : ∀ i j, |(M i j:ℝ)| ≤ A)
    (good : 0 ≤ ∑ x, ∑ y, aug1203 M (f x) (f y)) :
    0 ≤ pair1182 f (fun _ x y => score1204 M x y + fee1204 A*falling482 11 x) := by
  rw [translate1205]
  have z := good.trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    error1204 M A ha bound (f x) (f y))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,← Nat.cast_sum,total,div_eq_mul_inv] at z ⊢
  linarith

end Gap

open Finset
namespace Gap

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma bad1206 (f : Fin n → ℕ) (k : ℕ) (hk : 10 < k)
    (miss : n ≤ ∑ x, stage953 k (f x)) (A : ℝ) (ha : 0 ≤ A) :
    A*n ≤ ∑ x, fee1204 A*falling482 11 (f x) := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr miss) ha).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold fee1204
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  refine le_trans ?_ (tail482 _)
  unfold stage953
  split
  next b =>
    rw [if_pos (hk.trans_le b)]
    have t : k*f x-(if f x=k then 2 else 0) ≤ f x*(f x+2) :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul b (by omega))
    exact_mod_cast t
  next =>
    split <;> simp
    positivity

lemma coarse1206 (f : Fin n → ℕ) (total : (∑ x, f x)=n)
    (M : Mat1195) (A : ℝ) (ha : 0 ≤ A) (bound : ∀ i j, |(M i j:ℝ)| ≤ A)
    (pay : A*n ≤ ∑ x, fee1204 A*falling482 11 (f x)) :
    0 ≤ pair1182 f (fun _ x y => score1204 M x y + fee1204 A*falling482 11 x) := by
  rw [translate1205]
  have z (i j : ℕ) : i*(j:ℝ)*(-A) ≤ score1204 M i j := by
    unfold score1204
    split
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr ha)
    · exact mul_le_mul_of_nonneg_left (abs_le.mp (bound _ _)).1 (by positivity)
  have w := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => z (f x) (f y)
  simp only [← sum_mul,← mul_sum,← Nat.cast_sum,total] at w
  linarith [mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg (α:=ℝ) n)]

end Gap

open Finset
namespace Gap

def norm1207 (m : Fin 4) : ℤ :=
  [3350608830,6226628,84558022000,59632013000].getD m.val 0

lemma bounds1207 (m : Fin 4) :
    0 ≤ (norm1207 m : ℝ) ∧ ∀ i j, |(matrix1200 m i j:ℝ)| ≤ norm1207 m := by
  have a : ∀ a : Fin 4, 0 ≤ norm1207 a ∧ ∀ i j, |matrix1200 a i j| ≤ norm1207 a := by
    decide +kernel
  exact ⟨by exact_mod_cast (a m).1,fun i j => by exact_mod_cast (a m).2 i j⟩

theorem lower1207 (n : ℕ) [NeZero n] (m : Fin 4) :
    lower1187 n (score1204 (matrix1200 m)) (fee1204 (norm1207 m)) := by
  intro f total no
  obtain ⟨ha,bound⟩ := bounds1207 m
  by_cases b : ∀ t, (∑ x, charge1201 t (f x)) < 0
  · have h : ¬ ∀ k > 10, (∑ x, stage953 k (f x)) < n := fun h =>
      no (budget1202 f total b h)
    push Not at h
    obtain ⟨k,hk,miss⟩ := h
    exact coarse1206 f total _ _ ha bound (bad1206 f k hk miss _ ha)
  push Not at b
  obtain ⟨t,fail⟩ := b
  exact paid1205 f total _ _ ha bound (test1203 f _ (valid1200 m) t fail)

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def bias1208 (p : I → ℝ) (a : I → ℝ) (e z N : ℝ) (q : I → ℝ) :=
  (∑ i, (q i - p i)*a i) + z*(∑ i,p i^2) - e*(∑ i,p i*q i)^2 - N

noncomputable def offset1208 (p a : I → ℝ) (z N : ℝ) :=
  z*(∑ i,p i^2) - N - (∑ i,a i*p i)

omit [DecidableEq I] in
lemma mean1208 (p a : I → ℝ) (e z N : ℝ) (c : I → I → ℝ)
    (h : e*(∑ i, ∑ j,p i*p j*c i j) + N ≤ z*(∑ i,p i^2)) :
    0 ≤ offset1208 p a z N + (∑ i,a i*p i) + (∑ i,∑ j,-e*p i*p j*c i j) := by
  simp only [offset1208,mul_assoc,← mul_sum] at h ⊢
  rw [neg_mul]
  linarith

lemma biasEq1208 (p a : I → ℝ) (e z N : ℝ) (q : I → ℝ) (bits : ∀ i, q i=0 ∨ q i=1) :
    adjust1185 a (fun i j => -e*p i*p j) (offset1208 p a z N) q =
    bias1208 p a e z N q := by
  have prod (i j) : prod1185 q i j=q i*q j := by
    unfold prod1185
    split
    · subst j
      rcases bits i with z|z <;> simp [z]
    · rfl
  have eq : (∑ i, ∑ j, -e*p i*p j*prod1185 q i j) = -e*(∑ i,p i*q i)^2 := by
    rw [sq,sum_mul_sum]
    simp only [mul_sum,prod]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold adjust1185 offset1208 bias1208
  rw [eq]
  simp only [sub_mul,sum_sub_distrib,mul_comm (q _) (a _),mul_comm (p _) (a _)]
  ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def wins1209 (p : I → ℝ) (m : Fin 4) (a : I → ℝ) (e z N : ℝ) :=
  ∀ l : List I, l.Nodup → l.toFinset = univ →
  ∀ q : I → ℝ, (∀ i, q i=0 ∨ q i=1) →
    eval1181 p q l (score1204 (matrix1200 m)) + fee1204 (norm1207 m) +
    bias1208 p a e z N q < 0

lemma apply1209 {n : ℕ} [NeZero n] (V : I → Finset (Fin n)) (pos : ∀ i, 0 < (V i).card)
    (total : ∑ i, (V i).card = n) (m : Fin 4) (a : I → ℝ) (e z N : ℝ)
    (mean : e*(∑ i, ∑ j,share954 V i*share954 V j*corr954 V i j) + N ≤ z*(∑ i,share954 V i^2))
    (win : wins1209 (share954 V) m a e z N) :
    ∃ v : I → Fin n, budget953 (fun x => ∑ i, if x+v i ∈ V i then 1 else 0) := by
  let l := (univ : Finset I).toList
  have nd : l.Nodup := nodup_toList _
  have full : l.toFinset=univ := toList_toFinset _
  have h := (bounds1207 m).1
  refine shifts1188 V pos total l nd full _ a _ _ _
    (show 0 ≤ fee1204 (norm1207 m) by unfold fee1204;positivity)
    (mean1208 _ _ e z N _ mean) (lower1207 n m) ?_
  intro q bits
  rw [biasEq1208 _ _ _ _ _ _ bits]
  exact win l nd full q bits

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def dilute1210 (p : I → ℝ) (F G : ℝ) := fun i => F*p i + G*p i^2

noncomputable def focus1210 (p : I → ℝ) (j : I) (F G E D H J : ℝ) := fun i =>
  if i=j then E+J*p j else dilute1210 p (F+D*p j) (G+H*p j) i

def mild1210 := ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ),
  (∀ i, 0 < p i) → (∑ i,p i)=1 → (∀ i, p i ≤ 1/5) →
  wins1209 p 0 (dilute1210 p (-201643020) (-567661670)) 394403936 310001494 0 ∧
  wins1209 p 1 (dilute1210 p (-437457) (-1007968)) 0 427258 31189

def middle1210 := ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ),
  (∀ i, 0 < p i) → (∑ i,p i)=1 → ∀ j, 1/5 ≤ p j → p j ≤ 3/10 →
  (∀ i, i ≠ j → p i ≤ 3/10) →
  wins1209 p 2 (focus1210 p j (-11434469000) 26474613000 2704583000
    6147903000 (-84540022000) (-18334487000)) 0 0 0

def strong1210 := ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ),
  (∀ i, 0 < p i) → (∑ i,p i)=1 → ∀ j, 3/10 ≤ p j → p j ≤ 103/200 →
  (∀ i, i ≠ j → p i ≤ 1/2) →
  wins1209 p 3 (focus1210 p j (-4808662000) 2888234000 (-1290405000)
    (-5084834000) 26381162000 1390405000) 0 0 0

lemma other1210 (p : I → ℝ) (pos : ∀ i, 0 < p i) (full : (∑ i,p i)=1)
    (j : I) (mx : ∀ i, p i ≤ p j) (i : I) (ne : i ≠ j) : p i ≤ 1/2 := by
  have a : ∑ k ∈ ({i,j} : Finset I), p k ≤ ∑ k, p k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (pos k).le
  rw [sum_pair ne,full] at a
  linarith [mx i]

end Gap

open Finset
namespace Gap

theorem close1211 (a : mild1210) (b : middle1210) (c : strong1210)
    (n : ℕ) [NeZero n] : remaining1178 n := by
  intro I _ _ V pos total low cap
  let p := share954 V
  have nn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have pp (i : I) : 0 < p i := div_pos (by exact_mod_cast pos i) nn
  have full : ∑ i,p i=1 := by
    unfold p share954
    simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    exact mul_inv_cancel₀ nn.ne'
  by_cases small : ∀ i, p i ≤ 1/5
  · obtain ⟨l,r⟩ := a I p pp full small
    rcases low with h|h
    · exact apply1209 V pos total 1 _ 0 427258 31189 (by simpa using h) r
    · exact apply1209 V pos total 0 _ 394403936 310001494 0 (by simpa using h) l
  push Not at small
  obtain ⟨k,hk⟩ := small
  obtain ⟨j,_,hm⟩ := exists_max_image univ p ⟨k,mem_univ _⟩
  have mx (i) := hm i (mem_univ i)
  rcases le_total (p j) (3/10) with h|h
  · exact apply1209 V pos total 2 _ 0 0 0 (by simp)
      (b I p pp full j (hk.le.trans (mx k)) h (fun i _ => (mx i).trans h))
  · exact apply1209 V pos total 3 _ 0 0 0 (by simp)
      (c I p pp full j h (cap j).le (other1210 p pp full j mx))

end Gap

open Finset
namespace Gap

variable {I : Type}

lemma commute1215 (p q r s : ℝ) (F : Score1181) :
    act1181 p q (act1181 r s F) = act1181 r s (act1181 p q F) := by
  funext a b
  unfold act1181
  ring

lemma perm1215 (p q : I → ℝ) {l r : List I} (e : l.Perm r) (F : Score1181) :
    eval1181 p q l F = eval1181 p q r F := by
  induction e generalizing F with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b l =>
    simp only [eval1181]
    rw [commute1215]
  | trans _ _ left right => exact (left F).trans (right F)

lemma append1215 (p q : I → ℝ) (l r : List I) (F : Score1181) :
    ∃ G : Score1181, ∀ u : I → ℝ, (∀ i ∈ l, u i=p i) →
      eval1181 u q (l++r) F = eval1181 u q r G := by
  induction l generalizing F with
  | nil => exact ⟨F,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨G,h⟩ := ih (act1181 (p i) (q i) F)
    refine ⟨G,fun u m => ?_⟩
    rw [List.cons_append,eval1181,m i (by simp)]
    exact h u (fun j e => m j (by simp [e]))

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def move1217 (p : I → ℝ) (i j : I) (x y : ℝ) :=
  Function.update (Function.update p i x) j y

lemma sum1217 (p : I → ℝ) (i j : I) (ne : i ≠ j) (x y : ℝ) (f : I → ℝ → ℝ) :
    (∑ k, f k (move1217 p i j x y k)) =
    (∑ k ∈ univ \ {i,j}, f k (p k)) + (f i x + f j y) := by
  rw [← sum_sdiff (subset_univ ({i,j} : Finset I)),sum_pair ne]
  congr 1
  · refine sum_congr rfl fun k m => ?_
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at m
    simp [move1217,m.2.1,m.2.2]
  · simp [move1217,ne]

lemma end1217 (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (i j : I) (ne : i ≠ j) : l.Perm ((univ \ {i,j}).toList ++ [i,j]) := by
  apply (List.perm_ext_iff_of_nodup nd _).mpr
  · intro a
    rw [← List.mem_toFinset,full]
    simp
    tauto
  · rw [List.nodup_append]
    refine ⟨nodup_toList _,by simp [ne],?_⟩
    simp

lemma eval1217 (p q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (F : Score1181) (i j : I) (ne : i ≠ j) (h : q i=q j) (s : ℝ) :
    ∃ c d : ℝ, ∀ x y : ℝ, x+y=s →
      eval1181 (move1217 p i j x y) q l F = c+d*(x*y) := by
  obtain ⟨G,g⟩ := append1215 p q (univ \ {i,j}).toList [i,j] F
  let u := act1181 1 (q j) G 0 0
  refine ⟨G 0 0+s*(u-G 0 0),act1181 1 (q j) (act1181 1 (q j) G) 0 0-2*u+G 0 0,?_⟩
  intro x y e
  rw [perm1215 _ _ (end1217 l nd full i j ne),g]
  · simp only [eval1181,move1217,Function.update_of_ne ne,Function.update_self,h,← e]
    unfold u act1181
    ring
  · intro k m
    simp only [mem_toList,mem_sdiff,mem_insert,mem_singleton,not_or] at m
    simp [move1217,m.2.1,m.2.2]

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def obj1218 (q : I → ℝ) (l : List I) (M : Score1181) (h : ℝ)
    (a : I → ℝ → ℝ) (e z N : ℝ) (p : I → ℝ) :=
  eval1181 p q l M + h + bias1208 p (fun k => a k (p k)) e z N q

lemma curve1218 (p q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (M : Score1181) (h : ℝ) (a : I → ℝ → ℝ) (e z N F G : ℝ)
    (i j : I) (ne : i ≠ j) (same : q i=q j)
    (fi : ∀ t, a i t = F*t+G*t^2) (fj : ∀ t, a j t = F*t+G*t^2) (s : ℝ) :
    ∃ c d : ℝ, ∀ x y : ℝ, x+y=s →
      obj1218 q l M h a e z N (move1217 p i j x y) = c+d*(x*y) := by
  obtain ⟨b,r,law⟩ := eval1217 p q l nd full M i j ne same s
  let T := univ \ {i,j}
  let A := ∑ k ∈ T, (q k - p k)*a k (p k)
  let B := ∑ k ∈ T, p k^2
  let C := ∑ k ∈ T, p k*q k
  refine ⟨b+h+(A+(q j-s)*(F*s+G*s^2)+z*(B+s^2)-e*(C+s*q j)^2-N),
    r+2*F-2*q j*G+3*s*G-2*z,?_⟩
  intro x y g
  unfold obj1218 bias1208
  rw [law x y g,sum1217 p i j ne x y (fun k t => (q k-t)*a k t),
    sum1217 p i j ne x y (fun _ t => t^2),sum1217 p i j ne x y (fun k t => t*q k),
    fi,fj,same,← g]
  unfold A B C T
  ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma cont1219 (q : I → ℝ) (l : List I) (M : (I → ℝ) → Score1181)
    (hc : ∀ a b, Continuous fun p => M p a b) :
    Continuous fun p => eval1181 p q l (M p) := by
  induction l generalizing M with
  | nil => exact hc 0 0
  | cons i l ih =>
    simp only [eval1181]
    apply ih
    intro a b
    unfold act1181
    fun_prop

omit [DecidableEq I] in
lemma objCont1219 (q : I → ℝ) (l : List I) (M : Score1181) (h : ℝ)
    (a : I → ℝ → ℝ) (e z N : ℝ) (hc : ∀ i, Continuous (a i)) :
    Continuous (obj1218 q l M h a e z N) := by
  have t := cont1219 q l (fun _ => M) (fun _ _ => continuous_const)
  unfold obj1218 bias1208
  fun_prop

omit [DecidableEq I] in
lemma max1219 (lo hi p : I → ℝ) (hp : p ∈ Set.Icc lo hi) (s : ∑ i,p i=1)
    (f : (I → ℝ) → ℝ) (c : Continuous f) :
    ∃ r ∈ Set.Icc lo hi, (∑ i,r i)=1 ∧ f p ≤ f r ∧
      ∀ u ∈ Set.Icc lo hi, (∑ i,u i)=1 →
        f u ≤ f r ∧ (f r ≤ f u → (∑ i,u i^2) ≤ ∑ i,r i^2) := by
  let S := Set.Icc lo hi ∩ {u : I → ℝ | ∑ i,u i=1}
  have cs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have ps : p ∈ S := ⟨hp,s⟩
  obtain ⟨w,hw,win⟩ := cs.exists_isMaxOn ⟨p,ps⟩ c.continuousOn
  have cs' := cs.inter_right (isClosed_le (continuous_const (y := f w)) c)
  obtain ⟨r,⟨hr,hr'⟩,best⟩ := cs'.exists_isMaxOn ⟨w,hw,le_refl (f w)⟩
    (f := fun u => ∑ i,u i^2) (by fun_prop)
  refine ⟨r,hr.1,hr.2,(win ps).trans hr',fun u hu su => ?_⟩
  have us : u ∈ S := ⟨hu,su⟩
  exact ⟨(win us).trans hr',fun h => best ⟨us,le_trans hr' h⟩⟩

end Gap

open Finset
namespace Gap

lemma less1220 (P x y : ℝ) (hx : 0 < x) (h : x ≤ y) (hy : y < P) :
    ∃ u v : ℝ, u ∈ Set.Icc 0 P ∧ v ∈ Set.Icc 0 P ∧ u+v=x+y ∧ u*v < x*y := by
  obtain ⟨t,a,b⟩ := exists_between (lt_min hx (sub_pos.mpr hy))
  obtain ⟨b,c⟩ := lt_min_iff.mp b
  refine ⟨x-t,y+t,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by ring,?_⟩
  nlinarith [mul_pos a (show 0 < y-x+t by linarith)]

lemma equal1220 (P x y c d : ℝ) (hx : 0 < x) (hx' : x < P) (hy : 0 < y) (hy' : y < P)
    (best : ∀ u v : ℝ, u ∈ Set.Icc 0 P → v ∈ Set.Icc 0 P → u+v=x+y →
      c+d*(u*v) ≤ c+d*(x*y) ∧ (c+d*(x*y) ≤ c+d*(u*v) → u^2+v^2 ≤ x^2+y^2)) :
    x=y := by
  by_contra ne
  have mid : (x+y)/2 ∈ Set.Icc 0 P := ⟨by linarith,by linarith⟩
  have r := (best _ _ mid mid (by ring)).1
  have d0 : d ≤ 0 := by
    by_contra! dh
    have g : x*y < (x+y)/2*((x+y)/2) := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    linarith [mul_lt_mul_of_pos_left g dh]
  have spread : ∃ u v : ℝ, u ∈ Set.Icc 0 P ∧ v ∈ Set.Icc 0 P ∧ u+v=x+y ∧ u*v < x*y := by
    rcases le_total x y with h|h
    · exact less1220 P x y hx h hy'
    obtain ⟨v,u,a,b,k,m⟩ := less1220 P y x hy h hx'
    exact ⟨u,v,b,a,by linarith,by linarith⟩
  obtain ⟨u,v,a,b,k,m⟩ := spread
  have h := (best u v a b k).2 (add_le_add_right (mul_le_mul_of_nonpos_left m.le d0) _)
  nlinarith [congrArg (fun t => t^2) k]

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def fixed1221 (s : Finset I) (p : I → ℝ) (P : ℝ) : I → ℝ :=
  fun i => if i ∈ s then P else p i

def box1221 (s : Finset I) (p : I → ℝ) (P : ℝ) :=
  Set.Icc (fixed1221 s p 0) (fixed1221 s p P)

omit [Fintype I] in
lemma mem1221 (s : Finset I) (p : I → ℝ) (P : ℝ) (r : I → ℝ) :
    r ∈ box1221 s p P ↔ (∀ i ∈ s, r i ∈ Set.Icc 0 P) ∧ (∀ i ∉ s, r i=p i) := by
  constructor
  · intro ⟨l,h⟩
    exact ⟨fun i m => ⟨by simpa [fixed1221,m] using l i,by simpa [fixed1221,m] using h i⟩,
      fun i m => le_antisymm (by simpa [fixed1221,m] using h i) (by simpa [fixed1221,m] using l i)⟩
  · intro ⟨l,h⟩
    constructor <;> intro i <;> by_cases m : i ∈ s
    · simpa [fixed1221,m] using (l i m).1
    · simp [fixed1221,m,h i m]
    · simpa [fixed1221,m] using (l i m).2
    · simp [fixed1221,m,h i m]

omit [Fintype I] in
lemma stay1221 {s : Finset I} {p : I → ℝ} {P : ℝ} {r : I → ℝ}
    (mem : r ∈ box1221 s p P) {i j : I} (mi : i ∈ s) (mj : j ∈ s)
    {u v : ℝ} (hu : u ∈ Set.Icc 0 P) (hv : v ∈ Set.Icc 0 P) :
    move1217 r i j u v ∈ box1221 s p P := by
  rw [mem1221] at mem ⊢
  constructor <;> intro k m <;> by_cases b : k=j
  · subst k
    simpa [move1217] using hv
  · by_cases a : k=i
    · subst k
      simpa [move1217,b] using hu
    simpa [move1217,a,b] using mem.1 k m
  · subst k
    contradiction
  · have a : k ≠ i := by rintro rfl;contradiction
    simpa [move1217,a,b] using mem.2 k m

lemma vary1221 (r : I → ℝ) (i j : I) (ne : i ≠ j) (u v : ℝ) (g : ℝ → ℝ) :
    (∑ k, g (move1217 r i j u v k)) =
    (∑ k,g (r k)) - (g (r i)+g (r j)) + (g u+g v) := by
  rw [sum1217 r i j ne u v (fun _ x => g x),← sum_sdiff (subset_univ ({i,j} : Finset I)),sum_pair ne]
  ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def flat1222 (s : Finset I) (P : ℝ) (r q : I → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, q i=q j → 0 < r i → r i < P → 0 < r j → r j < P → r i=r j

theorem equalize1222 (p q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset = univ)
    (M : Score1181) (h : ℝ) (a : I → ℝ → ℝ) (e z N F G : ℝ) (hc : ∀ i, Continuous (a i))
    (s : Finset I) (P : ℝ) (unit : (∑ i,p i)=1) (hp : ∀ i ∈ s,p i ∈ Set.Icc 0 P)
    (eq : ∀ i ∈ s, ∀ t, a i t = F*t+G*t^2) :
    ∃ r ∈ box1221 s p P, (∑ i,r i)=1 ∧ flat1222 s P r q ∧
      obj1218 q l M h a e z N p ≤ obj1218 q l M h a e z N r := by
  have pm : p ∈ box1221 s p P := (mem1221 _ _ _ _).mpr ⟨hp,fun _ _ => rfl⟩
  let f := obj1218 q l M h a e z N
  obtain ⟨r,m,t,w,best⟩ := max1219 _ _ p pm unit f (objCont1219 _ _ _ _ _ _ _ _ hc)
  refine ⟨r,m,t,?_,w⟩
  intro i mi j mj same xi xi' yj yj'
  by_cases ne : i=j
  · rw [ne]
  obtain ⟨c,d,g⟩ := curve1218 r q l nd full M h a e z N F G i j ne same (eq i mi) (eq j mj) (r i+r j)
  have rg : f r=c+d*(r i*r j) := by
    simpa [f,move1217] using g (r i) (r j) rfl
  apply equal1220 P (r i) (r j) c d xi xi' yj yj'
  intro u v hu hv sum
  have eq : ∑ k, move1217 r i j u v k=1 := by
    rw [vary1221 r i j ne u v (fun x => x),t,sum]
    ring
  have b := best _ (stay1221 m mi mj hu hv) eq
  have fg : f (move1217 r i j u v) = c+d*(u*v) := g u v sum
  rw [rg,fg,vary1221 r i j ne u v (fun x => x^2)] at b
  exact ⟨b.1,fun k => by linarith [b.2 k]⟩

end Gap

open Finset
namespace Gap

variable {I : Type}

def bins1224 (p q : I → ℝ) (l : List I) (P x y : ℝ) (c d u v : ℕ) :=
  (∀ M, eval1181 p q l M =
    (act1181 y 0)^[v] ((act1181 x 1)^[u] ((act1181 P 0)^[d] ((act1181 P 1)^[c] M))) 0 0) ∧
  ∀ f : ℝ → ℝ → ℝ, (∀ a, f 0 a=0) →
    (l.map (fun k => f (p k) (q k))).sum =
    c*f P 1 + d*f P 0 + u*f x 1 + v*f y 0

lemma pass1224 (x y b t : ℝ) (n : ℕ) (M : Score1181) :
    (act1181 x b)^[n] (act1181 y t M) = act1181 y t ((act1181 x b)^[n] M) :=
  Function.Commute.iterate_left (f := act1181 x b) (g := act1181 y t) (commute1215 x b y t) n M

lemma binsExist1224 (p q : I → ℝ) (P x y : ℝ) (l : List I)
    (h : ∀ i ∈ l, p i=0 ∨ (p i=P ∧ q i=1) ∨ (p i=P ∧ q i=0) ∨
      (p i=x ∧ q i=1) ∨ (p i=y ∧ q i=0)) :
    ∃ c d u v : ℕ, bins1224 p q l P x y c d u v := by
  induction l with
  | nil => exact ⟨0,0,0,0,fun _ => rfl,fun _ _ => by simp⟩
  | cons i l ih =>
    obtain ⟨c,d,u,v,a,b⟩ := ih (fun j m => h j (by simp [m]))
    rcases h i (by simp) with e|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩
    · refine ⟨c,d,u,v,?_,?_⟩
      · intro M
        have he : act1181 0 (q i) M=M := by funext a b; simp [act1181]
        rw [eval1181,e,he,a]
      · intro f hz
        simp [e,hz,b f hz]
    · refine ⟨c+1,d,u,v,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring
    · refine ⟨c,d+1,u,v,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,pass1224,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring
    · refine ⟨c,d,u+1,v,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,pass1224,pass1224,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring
    · refine ⟨c,d,u,v+1,?_,?_⟩
      · intro M
        rw [eval1181,e,g,a,pass1224,pass1224,pass1224,Function.iterate_succ_apply]
      · intro f hz
        rw [List.map_cons,List.sum_cons,e,g,b f hz,Nat.cast_add,Nat.cast_one]
        ring

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma representative1225 {s : Finset I} {P : ℝ} {r q : I → ℝ} (a : ℝ) (hp : 0 ≤ P)
    (flat : flat1222 s P r q) : ∃ t ∈ Set.Icc 0 P,
      ∀ i ∈ s, q i=a → 0 < r i → r i < P → r i=t := by
  by_cases h : ∃ j ∈ s, q j=a ∧ 0 < r j ∧ r j < P
  · obtain ⟨j,m,e,u,v⟩ := h
    exact ⟨r j,⟨u.le,v.le⟩,fun i l g x y => flat i l j m (g.trans e.symm) x y u v⟩
  exact ⟨0,⟨le_rfl,hp⟩,fun i m e l u => False.elim (h ⟨i,m,e,l,u⟩)⟩

omit [Fintype I] in
lemma types1225 (s : Finset I) (P : ℝ) (hp : 0 ≤ P) (r q : I → ℝ) (l : List I)
    (full : l.toFinset=s) (hr : ∀ i ∈ s, r i ∈ Set.Icc 0 P)
    (flat : flat1222 s P r q) (bits : ∀ i, q i=0 ∨ q i=1) :
    ∃ x ∈ Set.Icc 0 P, ∃ y ∈ Set.Icc 0 P, ∃ c d u v, bins1224 r q l P x y c d u v := by
  obtain ⟨x,hx,a⟩ := representative1225 1 hp flat
  obtain ⟨y,hy,b⟩ := representative1225 0 hp flat
  refine ⟨x,hx,y,hy,binsExist1224 _ _ _ _ _ _ ?_⟩
  intro i m
  have mi : i ∈ s := by rwa [← full,List.mem_toFinset]
  obtain ⟨lo,hi⟩ := hr i mi
  rcases lo.eq_or_lt with h|h
  · exact .inl h.symm
  rcases hi.eq_or_lt with e|e
  · rcases bits i with z|z
    · exact .inr (.inr (.inl ⟨e,z⟩))
    · exact .inr (.inl ⟨e,z⟩)
  rcases bits i with z|z
  · exact .inr (.inr (.inr (.inr ⟨b i mi z h e,z⟩)))
  · exact .inr (.inr (.inr (.inl ⟨a i mi z h e,z⟩)))

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def tax1226 (F G t a : ℝ) := (a-t)*(F*t+G*t^2)

def simple1226 (P R : ℝ) (M : Score1181) (h F G e z : ℝ) :=
  ∀ c d u v : ℕ, ∀ x ∈ Set.Icc 0 P, ∀ y ∈ Set.Icc 0 P,
    (c+d:ℝ)*P+u*x+v*y=R →
    (act1181 y 0)^[v] ((act1181 x 1)^[u] ((act1181 P 0)^[d] ((act1181 P 1)^[c] M))) 0 0
      + h + (c*tax1226 F G P 1+d*tax1226 F G P 0+u*tax1226 F G x 1+v*tax1226 F G y 0)
      + z*((c+d:ℝ)*P^2+u*x^2+v*y^2) - e*(c*P+u*x)^2 < 0

omit [Fintype I] in
lemma apply1226 {P R : ℝ} {M : Score1181} {h F G e z : ℝ}
    (law : simple1226 P R M h F G e z) (hp : 0 ≤ P) (s : Finset I)
    (r q : I → ℝ) (l : List I) (nd : l.Nodup) (full : l.toFinset=s)
    (hr : ∀ i ∈ s, r i ∈ Set.Icc 0 P) (flat : flat1222 s P r q)
    (bits : ∀ i, q i=0 ∨ q i=1) (sum : ∑ i ∈ s,r i=R) :
    eval1181 r q l M+h+(∑ i ∈ s,tax1226 F G (r i) (q i))+
    z*(∑ i ∈ s,r i^2)-e*(∑ i ∈ s,r i*q i)^2 < 0 := by
  obtain ⟨x,hx,y,hy,c,d,u,v,b,g⟩ := types1225 s P hp r q l full hr flat bits
  have t (f : ℝ → ℝ → ℝ) (w : ∀ a, f 0 a=0) :
      (∑ i ∈ s,f (r i) (q i)) = c*f P 1+d*f P 0+u*f x 1+v*f y 0 := by
    rw [← full,List.sum_toFinset _ nd,g f w]
  rw [t (fun x _ => x) (by simp)] at sum
  rw [b,t (tax1226 F G) (by simp [tax1226]),t (fun x _ => x^2) (by simp),
    t (fun x b => x*b) (by simp)]
  simpa only [add_mul,mul_zero,mul_one,add_zero] using law c d u v x hx y hy (by linarith)

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def mat1227 (m : Fin 4) := score1204 (matrix1200 m)
noncomputable def err1227 (m : Fin 4) := fee1204 (norm1207 m)

lemma diffuse1227 (P : ℝ) (hp : 0 ≤ P) (m : Fin 4) (F G e z N : ℝ)
    (test : simple1226 P 1 (mat1227 m) (err1227 m-N) F G e z) (p : I → ℝ)
    (pos : ∀ i, 0 < p i) (unit : (∑ i,p i)=1) (cap : ∀ i,p i ≤ P) :
    wins1209 p m (dilute1210 p F G) e z N := by
  intro l nd full q bits
  let a := fun (_ : I) (t : ℝ) => F*t+G*t^2
  obtain ⟨r,mem,sum,flat,inc⟩ := equalize1222 p q l nd full (mat1227 m) (err1227 m) a
    e z N F G (by unfold a;intro;fun_prop) univ P unit (fun i _ => ⟨(pos i).le,cap i⟩)
    (fun _ _ _ => rfl)
  apply lt_of_le_of_lt inc
  have b := apply1226 test hp univ r q l nd full ((mem1221 _ _ _ _).mp mem).1 flat bits sum
  unfold obj1218 bias1208
  unfold tax1226 at b
  unfold a
  linarith

def light1227 :=
  simple1226 (1/5) 1 (mat1227 0) (err1227 0-0) (-201643020) (-567661670) 394403936 310001494 ∧
  simple1226 (1/5) 1 (mat1227 1) (err1227 1-31189) (-437457) (-1007968) 0 427258

lemma light1227_ok (h : light1227) : mild1210 := by
  intro I _ _ p pos unit cap
  exact ⟨diffuse1227 _ (by norm_num) 0 _ _ _ _ 0 h.1 p pos unit cap,
    diffuse1227 _ (by norm_num) 1 _ _ _ _ 31189 h.2 p pos unit cap⟩

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def head1228 (P b a : ℝ) (m : Fin 4) (F G E : ℝ) :=
  simple1226 P (1-b) (act1181 b a (mat1227 m)) (err1227 m+(a-b)*E) F G 0 0

noncomputable def scale1228 (j : I) (F G E : ℝ) (i : I) (t : ℝ) :=
  if i=j then E else F*t+G*t^2

lemma first1228 (P b : ℝ) (hp : 0 ≤ P) (m : Fin 4) (F G E : ℝ)
    (r q : I → ℝ) (j : I) (bits : ∀ i,q i=0 ∨ q i=1)
    (l : List I) (nd : l.Nodup) (full : l.toFinset=univ)
    (hr : ∀ i ∈ univ.erase j,r i ∈ Set.Icc 0 P)
    (flat : flat1222 (univ.erase j) P r q) (sum : ∑ i,r i=1) (hj : r j=b)
    (test : head1228 P b (q j) m F G E) :
    obj1218 q l (mat1227 m) (err1227 m) (scale1228 j F G E) 0 0 0 r < 0 := by
  let L := (univ.erase j).toList
  have n : L.Nodup := nodup_toList _
  have f : L.toFinset = univ.erase j := toList_toFinset _
  have per : l.Perm (j::L) := by
    refine (List.perm_ext_iff_of_nodup nd (List.nodup_cons.mpr ⟨?_,n⟩)).mpr ?_
    · simp [L]
    · intro k
      rw [← List.mem_toFinset,full,← List.mem_toFinset (l:=j::L),List.toFinset_cons,f,
        insert_erase (mem_univ _)]
  have t := sum_erase_add univ r (mem_univ j)
  rw [sum,hj] at t
  have u := apply1226 test hp _ r q L n f hr flat bits (by linarith)
  have pay : (∑ i,(q i-r i)*scale1228 j F G E i (r i)) =
      (∑ i ∈ univ.erase j,tax1226 F G (r i) (q i))+(q j-b)*E := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    congr 1
    · exact sum_congr rfl fun i h => by simp [scale1228,(mem_erase.mp h).1,tax1226]
    · simp [scale1228,hj]
  unfold obj1218 bias1208
  rw [perm1215 _ _ per,eval1181,hj,pay]
  linarith

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I] [DecidableEq I]

def peak1229 (P lo hi : ℝ) (m : Fin 4) (F G E D H J : ℝ) :=
  ∀ b ∈ Set.Icc lo hi, ∀ a : ℝ, a=0 ∨ a=1 →
    head1228 P b a m (F+D*b) (G+H*b) (E+J*b)

lemma peak1229_ok {P lo hi : ℝ} (hp : 0 ≤ P) {m : Fin 4} {F G E D H J : ℝ}
    (test : peak1229 P lo hi m F G E D H J) (p : I → ℝ)
    (pos : ∀ i, 0 < p i) (unit : (∑ i,p i)=1) (j : I) (low : lo ≤ p j)
    (high : p j ≤ hi) (cap : ∀ i,i ≠ j → p i ≤ P) :
    wins1209 p m (focus1210 p j F G E D H J) 0 0 0 := by
  intro l nd full q bits
  let a := scale1228 j (F+D*p j) (G+H*p j) (E+J*p j)
  have hc (i : I) : Continuous (a i) := by
    unfold a scale1228
    by_cases h : i=j <;> simp only [h,↓reduceIte] <;> fun_prop
  obtain ⟨r,mem,sum,flat,inc⟩ := equalize1222 p q l nd full (mat1227 m) (err1227 m) a
    0 0 0 (F+D*p j) (G+H*p j) hc (univ.erase j) P unit
    (fun i h => ⟨(pos i).le,cap i (mem_erase.mp h).1⟩)
    (fun i h t => by simp [a,scale1228,(mem_erase.mp h).1])
  obtain ⟨hr,hj⟩ := (mem1221 _ _ _ _).mp mem
  exact inc.trans_lt (first1228 P (p j) hp m _ _ _ r q j bits l nd full hr flat sum
    (hj j (notMem_erase _ _)) (test (p j) ⟨low,high⟩ (q j) (bits j)))

def bands1229 :=
  peak1229 (3/10) (1/5) (3/10) 2 (-11434469000) 26474613000 2704583000
    6147903000 (-84540022000) (-18334487000) ∧
  peak1229 (1/2) (3/10) (103/200) 3 (-4808662000) 2888234000 (-1290405000)
    (-5084834000) 26381162000 1390405000

lemma bands1229_ok (h : bands1229) : middle1210 ∧ strong1210 := by
  constructor
  · intro I _ _
    exact peak1229_ok (by norm_num) h.1
  · intro I _ _
    exact peak1229_ok (by norm_num) h.2

end Gap

open Finset
namespace Gap

noncomputable def delta1232 (a : ℝ) (M : Score1181) : Score1181 := fun i j =>
  M (i+1) j + M i (j+1) - 2*M i j +
    a*(M (i+1) (j+1)-M (i+1) j-M i (j+1)+M i j)

lemma expand1232 (a x : ℝ) (M : Score1181) (i j : ℕ) :
    act1181 x a M i j = M i j+x*delta1232 a M i j := by
  unfold act1181 delta1232
  ring

lemma linear1232 (x a t : ℝ) (M N : Score1181) (k : ℕ) :
    (act1181 x a)^[k] (fun i j => M i j+t*N i j) =
    fun i j => (act1181 x a)^[k] M i j+t*(act1181 x a)^[k] N i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i j
    simp only [Function.iterate_succ_apply',ih,act1181]
    ring

noncomputable def real1232 (x y : ℝ) (u v : ℕ) (M : Score1181) :=
  (act1181 x 1)^[u] ((act1181 y 0)^[v] M) 0 0

lemma next1232 (x y : ℝ) (u v : ℕ) (M : Score1181) :
    real1232 x y u (v+1) M = real1232 x y u v M + y*real1232 x y u v (delta1232 0 M) := by
  have e : act1181 y 0 M = fun i j => M i j+y*delta1232 0 M i j :=
    funext fun i => funext fun j => expand1232 _ _ _ i j
  unfold real1232
  rw [Function.iterate_succ_apply,e,linear1232,linear1232]

lemma base1232 (x y : ℝ) (u : ℕ) (M : Score1181) :
    real1232 x y (u+1) 0 M = real1232 x y u 0 M + x*real1232 x y u 0 (delta1232 1 M) := by
  have e : act1181 x 1 M = fun i j => M i j+x*delta1232 1 M i j :=
    funext fun i => funext fun j => expand1232 _ _ _ i j
  unfold real1232
  simp only [Function.iterate_zero_apply]
  rw [Function.iterate_succ_apply,e,linear1232]

end Gap

open Finset
namespace Gap

noncomputable def poly1233 (k u : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range k, (u.choose i : ℝ)*x^i*f (k-i) i

lemma pascal1233 (k u : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :
    poly1233 (k+1) (u+1) x f =
    poly1233 (k+1) u x f+x*poly1233 k u x (fun r i => f r (i+1)) := by
  unfold poly1233
  rw [sum_range_succ',sum_range_succ' (n:=k),mul_sum,add_right_comm,← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by
      rw [Nat.choose, Nat.cast_add,pow_succ,Nat.succ_sub_succ_eq_sub]
      ring
  · simp

lemma base1233 (k : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :
    poly1233 (k+1) 0 x f = f (k+1) 0 := by
  unfold poly1233
  rw [sum_range_succ']
  simp

noncomputable def slice1233 (k : ℕ) (x y : ℝ) (u v : ℕ) (M : Score1181) :=
  poly1233 k v y fun r j =>
    poly1233 r u x fun _ i => (delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0

lemma next1233 (k : ℕ) (x y : ℝ) (u v : ℕ) (M : Score1181) :
    slice1233 (k+1) x y u (v+1) M =
    slice1233 (k+1) x y u v M + y*slice1233 k x y u v (delta1232 0 M) := by
  unfold slice1233
  rw [pascal1233]
  simp only [Function.iterate_succ_apply]

lemma first1233 (k : ℕ) (x y : ℝ) (u : ℕ) (M : Score1181) :
    slice1233 (k+1) x y (u+1) 0 M =
    slice1233 (k+1) x y u 0 M + x*slice1233 k x y u 0 (delta1232 1 M) := by
  unfold slice1233
  rw [base1233,base1233,pascal1233]
  cases k with
  | zero => simp [poly1233]
  | succ k => simp only [base1233,Function.iterate_zero_apply,Function.iterate_succ_apply]

end Gap

open Finset
namespace Gap

def norm1234 (M : Score1181) (A : ℝ) := ∀ i j, |M i j| ≤ A

lemma diff1234 {M : Score1181} {A : ℝ} (h : norm1234 M A) {a : ℝ} (b : a=0 ∨ a=1) :
    norm1234 (delta1232 a M) (4*A) := by
  intro i j
  have t := abs_le.mp (h i j)
  have l := abs_le.mp (h (i+1) j)
  have r := abs_le.mp (h i (j+1))
  have s := abs_le.mp (h (i+1) (j+1))
  unfold delta1232
  rcases b with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith

lemma step1234 {M : Score1181} {A : ℝ} (h : norm1234 M A) {a x : ℝ}
    (b : a=0 ∨ a=1) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    norm1234 (act1181 x a M) A := by
  intro i j
  have w (p q : ℕ) (u : ℝ) (hu : 0 ≤ u) := abs_le.mp
    (show |u*M p q| ≤ u*A by rw [abs_mul,abs_of_nonneg hu];exact mul_le_mul_of_nonneg_left (h p q) hu)
  obtain ⟨hl,hh⟩ := hx
  unfold act1181
  rcases b with rfl|rfl
  · have t := w i j (1-2*x) (by linarith)
    have l := w (i+1) j x hl
    have r := w i (j+1) x hl
    apply abs_le.mpr
    constructor <;> linarith
  · have t := w i j (1-x) (by linarith)
    have l := w (i+1) (j+1) x hl
    apply abs_le.mpr
    constructor <;> linarith

lemma iter1234 {M : Score1181} {A : ℝ} (h : norm1234 M A) {a x : ℝ}
    (b : a=0 ∨ a=1) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (n : ℕ) :
    norm1234 ((act1181 x a)^[n] M) A := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step1234 ih b hx

end Gap

open Finset
namespace Gap

noncomputable def rem1235 (k : ℕ) (r A : ℝ) :=
  A * (4*r)^k / (k.factorial:ℝ)

lemma step1235 (k : ℕ) (r x A : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ A) :
    rem1235 (k+1) r A + x*rem1235 k r (4*A) ≤ rem1235 (k+1) (r+x) A := by
  have t := (Commute.all (4*r) (4*x)).pow_add_mul_le_add_pow (by positivity) (by positivity) (k+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,← mul_add] at t
  unfold rem1235
  have h : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith [mul_le_mul_of_nonneg_left t ha]

lemma combine1235 {k : ℕ} {r x A a b c d : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (ha : 0 ≤ A)
    (l : |a-b| ≤ rem1235 (k+1) r A) (s : |c-d| ≤ rem1235 k r (4*A)) :
    |a+x*c-(b+x*d)| ≤ rem1235 (k+1) (r+x) A := by
  rw [show a+x*c-(b+x*d)=a-b+x*(c-d) by ring]
  refine (abs_add_le _ _).trans ((add_le_add l ?_).trans (step1235 k r x A hr hx ha))
  rw [abs_mul,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left s hx

end Gap

open Finset
namespace Gap

lemma zero1236 (x y : ℝ) (u v : ℕ) {M : Score1181} {A : ℝ} (h : norm1234 M A)
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |real1232 x y u v M-slice1233 0 x y u v M| ≤ rem1235 0 (u*x+v*y) A := by
  simp only [slice1233,poly1233,range_zero,sum_empty,sub_zero,rem1235,pow_zero,mul_one,
    Nat.factorial_zero,Nat.cast_one,div_one]
  exact iter1234 (iter1234 h (.inl rfl) hy v) (.inr rfl) hx u 0 0

lemma cut1236 (x y : ℝ) (u v k : ℕ) {M : Score1181} {A : ℝ} (ha : 0 ≤ A)
    (h : norm1234 M A) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    |real1232 x y u v M-slice1233 k x y u v M| ≤ rem1235 k (u*x+v*y) A := by
  have x0 := hx.1
  have y0 := hy.1
  induction v generalizing k M A with
  | zero =>
    induction u generalizing k M A with
    | zero =>
      cases k with
      | zero => exact zero1236 _ _ _ _ h hx hy
      | succ k => simp [slice1233,base1233,real1232,rem1235]
    | succ u ih =>
      cases k with
      | zero => exact zero1236 _ _ _ _ h hx hy
      | succ k =>
        rw [base1232,first1233,show ((u+1:ℕ):ℝ)*x+((0:ℕ):ℝ)*y = u*x+((0:ℕ):ℝ)*y+x by push_cast;ring]
        exact combine1235 (by positivity) x0 ha (ih _ ha h)
          (ih _ (by positivity) (diff1234 h (.inr rfl)))
  | succ v ih =>
    cases k with
    | zero => exact zero1236 _ _ _ _ h hx hy
    | succ k =>
      rw [next1232,next1233,show u*x+((v+1:ℕ):ℝ)*y = u*x+v*y+y by push_cast;ring]
      exact combine1235 (by positivity) y0 ha (ih _ ha h)
        (ih _ (by positivity) (diff1234 h (.inl rfl)))

end Gap

open Finset
namespace Gap

noncomputable def factor1238 (t x : ℝ) (i : ℕ) :=
  (∏ k ∈ range i,(t-k*x)) / (i.factorial:ℝ)

lemma factorEq1238 (u : ℕ) (x : ℝ) (i : ℕ) :
    factor1238 (u*x) x i = (u.choose i:ℝ)*x^i := by
  induction i with
  | zero => simp [factor1238]
  | succ i ih =>
    have e : (u.choose (i+1):ℝ)*((i:ℝ)+1) = (u.choose i:ℝ)*(u-i:ℝ) := by
      by_cases h : i ≤ u
      · have d := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq u i)
        simpa [Nat.cast_sub h] using d
      · simp [Nat.choose_eq_zero_of_lt (show u < i by omega),Nat.choose_eq_zero_of_lt (show u < i+1 by omega)]
    have r : factor1238 (u*x) x (i+1)=factor1238 (u*x) x i * ((u:ℝ)*x-i*x)/(i+1:ℝ) := by
      unfold factor1238
      rw [prod_range_succ,Nat.factorial_succ]
      push_cast
      field_simp
    rw [r,ih,div_eq_iff (by positivity),pow_succ]
    linear_combination -(x^i*x)*e

noncomputable def expr1238 (k : ℕ) (t w x y : ℝ) (M : Score1181) :=
  ∑ j ∈ range k, factor1238 w y j * ∑ i ∈ range (k-j),
    factor1238 t x i * (delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0

lemma exprEq1238 (k : ℕ) (x y : ℝ) (u v : ℕ) (M : Score1181) :
    expr1238 k (u*x) (v*y) x y M = slice1233 k x y u v M := by
  simp only [expr1238,factorEq1238,slice1233,poly1233]

end Gap

open Finset
namespace Gap

def axis1239 (P t x : ℝ) :=
  x ∈ Set.Icc 0 P ∧ ∃ u : ℕ, 0 < u ∧ t=u*x

def shrink1239 (u : ℕ) (x : ℝ) := if u=0 then 0 else x

lemma shrinkEq1239 (u : ℕ) (x : ℝ) : (u:ℝ)*shrink1239 u x=u*x := by
  by_cases b : u=0 <;> simp [shrink1239,b]

lemma axisEq1239 (P x : ℝ) (u : ℕ) (hx : x ∈ Set.Icc (0:ℝ) P) :
    axis1239 P (u*shrink1239 u x) (shrink1239 u x) := by
  by_cases h : u=0
  · subst u
    refine ⟨?_,1,by decide,?_⟩
    · simp [shrink1239,hx.1.trans hx.2]
    · simp [shrink1239]
  · exact ⟨by simpa [shrink1239,h],u,Nat.pos_of_ne_zero h,rfl⟩

lemma shrinkIter1239 (u : ℕ) (x a : ℝ) :
    (act1181 (shrink1239 u x) a)^[u]=(act1181 x a)^[u] := by
  by_cases h : u=0 <;> simp [shrink1239,h]

lemma shrinkPay1239 (u : ℕ) (x a F G : ℝ) :
    (u*shrink1239 u x)*(a-shrink1239 u x)*(F+G*shrink1239 u x) = u*tax1226 F G x a := by
  by_cases h : u=0
  · simp [h]
  · simp only [shrink1239,if_neg h,tax1226]
    ring

lemma shrinkSq1239 (u : ℕ) (x : ℝ) :
    (u*shrink1239 u x)*shrink1239 u x = u*x^2 := by
  by_cases h : u=0 <;> simp [shrink1239,h,pow_two,mul_assoc]

end Gap

open Finset
namespace Gap

noncomputable def cap1240 (P : ℝ) (c d : ℕ) (M : Score1181) :=
  (act1181 P 0)^[d] ((act1181 P 1)^[c] M)

def major1240 (P R : ℝ) (M : Score1181) (h F G e z A : ℝ) (c d k : ℕ) :=
  ∀ t w x y : ℝ, axis1239 P t x → axis1239 P w y → (c+d:ℝ)*P+t+w=R →
    expr1238 k t w x y (cap1240 P c d M) + rem1235 k (t+w) A + h +
    (c*tax1226 F G P 1 + d*tax1226 F G P 0 + t*(1-x)*(F+G*x) + w*(0-y)*(F+G*y)) +
    z*((c+d:ℝ)*P^2+t*x+w*y)-e*(c*P+t)^2 < 0

lemma majorEq1240 {P R : ℝ} {M : Score1181} {h F G e z A : ℝ} {c d k : ℕ}
    (law : major1240 P R M h F G e z A c d k) (ha : 0 ≤ A) (hM : norm1234 M A)
    (hp : P ∈ Set.Icc (0:ℝ) (1/2)) (u v : ℕ)
    (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) P) (hy : y ∈ Set.Icc (0:ℝ) P)
    (s : (c+d:ℝ)*P+u*x+v*y=R) :
    (act1181 y 0)^[v] ((act1181 x 1)^[u] (cap1240 P c d M)) 0 0
      + h + (c*tax1226 F G P 1+d*tax1226 F G P 0+u*tax1226 F G x 1+v*tax1226 F G y 0)
      + z*((c+d:ℝ)*P^2+u*x^2+v*y^2) - e*(c*P+u*x)^2 < 0 := by
  have b := axisEq1239 P x u hx
  have g := axisEq1239 P y v hy
  have l := law _ _ _ _ b g (by rwa [shrinkEq1239,shrinkEq1239])
  have n : norm1234 (cap1240 P c d M) A :=
    iter1234 (iter1234 hM (.inr rfl) hp c) (.inl rfl) hp d
  have t := (abs_le.mp (cut1236 (shrink1239 u x) (shrink1239 v y) u v k ha n
    ⟨b.1.1,b.1.2.trans hp.2⟩ ⟨g.1.1,g.1.2.trans hp.2⟩)).2
  rw [exprEq1238,shrinkPay1239,shrinkPay1239,shrinkSq1239,shrinkSq1239] at l
  have he := Function.Commute.iterate_iterate (f := act1181 y 0) (g := act1181 x 1)
    (commute1215 y 0 x 1) v u (cap1240 P c d M)
  rw [he]
  unfold real1232 at t
  rw [shrinkIter1239,shrinkIter1239] at t
  simp only [shrinkEq1239] at l t
  linarith

end Gap

open Finset
namespace Gap

def check1241 (P R : ℝ) (M : Score1181) (h F G e z A : ℝ) (C : ℕ) :=
  ∀ c d : ℕ, c+d ≤ C → (c+d:ℝ)*P ≤ R → ∃ k, major1240 P R M h F G e z A c d k

lemma sufficient1241 {P R : ℝ} {M : Score1181} {h F G e z A : ℝ} {C : ℕ}
    (law : check1241 P R M h F G e z A C) (ha : 0 ≤ A) (hM : norm1234 M A)
    (hp : P ∈ Set.Icc (0:ℝ) (1/2)) (lt : R < (C+1:ℝ)*P) :
    simple1226 P R M h F G e z := by
  intro c d u v x hx y hy s
  have b : (c+d:ℝ)*P ≤ R := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) hx.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) hy.1]
  have hcd : c+d ≤ C := by
    by_contra! h
    have e : (C+1:ℝ) ≤ (c+d:ℝ) := by exact_mod_cast h
    exact (not_lt.mpr ((mul_le_mul_of_nonneg_right e hp.1).trans b)) lt
  obtain ⟨k,g⟩ := law c d hcd b
  exact majorEq1240 g ha hM hp u v x y hx hy s

lemma matBound1241 (m : Fin 4) : norm1234 (mat1227 m) (100*(norm1207 m:ℝ)) := by
  intro i j
  obtain ⟨ha,h⟩ := bounds1207 m
  unfold mat1227 score1204
  split
  next => rw [abs_zero];positivity
  next no =>
    have l : (i:ℝ) ≤ 10 := by exact_mod_cast (show i ≤ 10 by omega)
    have r : (j:ℝ) ≤ 10 := by exact_mod_cast (show j ≤ 10 by omega)
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (i:ℝ)*j by positivity)]
    exact mul_le_mul (by nlinarith [mul_le_mul l r (Nat.cast_nonneg (α:=ℝ) j) (by norm_num)])
      (h _ _) (abs_nonneg _) (by norm_num)

end Gap

open Finset
namespace Gap

lemma top1242 {M : Score1181} {A a b : ℝ} (ha : 0 ≤ A) (h : norm1234 M A)
    (bit : a=0 ∨ a=1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    norm1234 (act1181 b a M) (3*A) := by
  intro i j
  have t := abs_le.mp (h i j)
  have l := abs_le.mp (h (i+1) j)
  have r := abs_le.mp (h i (j+1))
  have s := abs_le.mp (h (i+1) (j+1))
  have w : |act1181 1 a M i j| ≤ 3*A := by
    unfold act1181
    rcases bit with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith
  have u := mul_le_mul_of_nonneg_left w hb.1
  have v := mul_le_mul_of_nonneg_left (h i j) (sub_nonneg.mpr hb.2)
  rw [show act1181 b a M i j = (1-b)*M i j + b*act1181 1 a M i j by unfold act1181;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb.2)]

def topCheck1242 (P lo hi : ℝ) (C : ℕ) (m : Fin 4) (F G E D H J : ℝ) :=
  ∀ b ∈ Set.Icc lo hi, ∀ a : ℝ, a=0 ∨ a=1 →
    check1241 P (1-b) (act1181 b a (mat1227 m)) (err1227 m+(a-b)*(E+J*b))
      (F+D*b) (G+H*b) 0 0 (3*(100*(norm1207 m:ℝ))) C

lemma topCheck1242_ok {P lo hi : ℝ} {C : ℕ} {m : Fin 4} {F G E D H J : ℝ}
    (law : topCheck1242 P lo hi C m F G E D H J) (hp : P ∈ Set.Icc (0:ℝ) (1/2))
    (hl : 0 ≤ lo) (hh : hi ≤ 1) (lt : 1-lo < (C+1:ℝ)*P) :
    peak1229 P lo hi m F G E D H J := by
  intro b hb a bit
  have r := (bounds1207 m).1
  exact sufficient1241 (law b hb a bit) (by positivity)
    (top1242 (by positivity) (matBound1241 m) bit ⟨hl.trans hb.1,hb.2.trans hh⟩) hp
    (by linarith [hb.1])

end Gap

open Finset
namespace Gap

def plain1243 (m : Fin 4) (F G e z N : ℝ) :=
  check1241 (1/5) 1 (mat1227 m) (err1227 m-N) F G e z (100*(norm1207 m:ℝ)) 5

def four1243 :=
  plain1243 0 (-201643020) (-567661670) 394403936 310001494 0 ∧
  plain1243 1 (-437457) (-1007968) 0 427258 31189 ∧
  topCheck1242 (3/10) (1/5) (3/10) 2 2 (-11434469000) 26474613000 2704583000
    6147903000 (-84540022000) (-18334487000) ∧
  topCheck1242 (1/2) (3/10) (103/200) 1 3 (-4808662000) 2888234000 (-1290405000)
    (-5084834000) 26381162000 1390405000

lemma plain1243_ok {m : Fin 4} {F G e z N : ℝ} (law : plain1243 m F G e z N) :
    simple1226 (1/5) 1 (mat1227 m) (err1227 m-N) F G e z := by
  have ha := (bounds1207 m).1
  exact sufficient1241 law (by positivity) (matBound1241 m) (by constructor <;> norm_num) (by norm_num)

lemma four1243_ok (law : four1243) : light1227 ∧ bands1229 := by
  obtain ⟨a,b,c,d⟩ := law
  refine ⟨⟨plain1243_ok a,plain1243_ok b⟩,?_,?_⟩
  · apply topCheck1242_ok c <;> norm_num [Set.mem_Icc]
  · apply topCheck1242_ok d <;> norm_num [Set.mem_Icc]

end Gap

open Finset
namespace Gap

def packed1249 (k n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, f i * (2^(k+1))^i

lemma split1249 (k n : ℕ) (f : ℕ → ℕ) :
    packed1249 k (n+1) f = f 0 + 2^(k+1)*packed1249 k n (fun i => f (i+1)) := by
  unfold packed1249
  rw [sum_range_succ',add_comm,pow_zero,mul_one,mul_sum]
  exact congrArg (f 0 + ·) (sum_congr rfl fun i _ => by rw [pow_succ];ring)

lemma bit1249 (k n i : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^(k+1)) (hi : i < n) :
    (packed1249 k n f).testBit (k+i*(k+1))=(f i).testBit k := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [split1249]
    cases i with
    | zero =>
      have h := Nat.testBit_mod_two_pow (f 0+2^(k+1)*packed1249 k n (fun i => f (i+1))) (k+1) k
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega)),
        Nat.lt_succ_self,decide_true,Bool.true_and] at h
      simpa using h.symm
    | succ i =>
      rw [Nat.succ_mul,← add_assoc,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih i _ (fun j hj => hf (j+1) (by omega)) (by omega)

lemma sign1249 (k n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^(k+1))
    (ok : packed1249 k n f &&& packed1249 k n (fun _ => 2^k) = packed1249 k n (fun _ => 2^k)) :
    ∀ i < n, 2^k ≤ f i := by
  intro i hi
  have t := congrArg (fun x : ℕ => x.testBit (k+i*(k+1))) ok
  have p : 2^k < (2:ℕ)^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  change (_ &&& _ : ℕ).testBit _ = _ at t
  rw [Nat.testBit_and,bit1249 k n i f hf hi,bit1249 k n i _ (fun _ _ => p) hi] at t
  by_contra! h
  simp [Nat.testBit_lt_two_pow h,Nat.testBit_eq_decide_div_mod_eq] at t

end Gap

open Finset
namespace Gap

def mask1251 (k n : ℕ) := 2^k*((((2:ℕ)^(k+1))^n-1)/(2^(k+1)-1))

lemma maskEq1251 (k n : ℕ) : mask1251 k n=packed1249 k n (fun _ => 2^k) := by
  have t : 2 ≤ (2:ℕ)^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  unfold mask1251 packed1249
  rw [← Nat.geomSum_eq t,mul_sum]

def signed1251 (k n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * ((2:ℤ)^(k+1))^i

def pass1251 (k n : ℕ) (z : ℤ) :=
  ((z+mask1251 k n).toNat &&& mask1251 k n) = mask1251 k n

theorem signs1251 {k n : ℕ} (f : ℕ → ℤ) (small : ∀ i < n, |f i| < (2:ℤ)^k)
    (ok : pass1251 k n (signed1251 k n f)) : ∀ i < n, 0 ≤ f i := by
  let g := fun i => (f i+2^k).toNat
  have eq (i) (hi : i < n) : (g i:ℤ) = f i+2^k :=
    Int.toNat_of_nonneg (by have := abs_lt.mp (small i hi);omega)
  have bd (i) (hi : i < n) : g i < 2^(k+1) := by
    have := abs_lt.mp (small i hi)
    have h : (g i:ℤ)<2^(k+1) := by rw [eq i hi,pow_succ];omega
    exact_mod_cast h
  have h : (packed1249 k n g:ℤ) = signed1251 k n f + packed1249 k n (fun _ => 2^k) := by
    unfold packed1249 signed1251
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [eq i (mem_range.mp hi),add_mul]
  unfold pass1251 at ok
  rw [maskEq1251,← h,Int.toNat_natCast] at ok
  intro i hi
  have z : (2:ℤ)^k ≤ g i := by exact_mod_cast sign1249 k n g bd ok i hi
  rw [eq i hi] at z
  omega

end Gap

open Finset
namespace Gap

variable {I : Type} [Fintype I]

def chunk1252 (i : I → ℕ) (f : I → ℤ) (j : ℕ) :=
  ∑ t ∈ univ.filter (fun t => i t=j),f t

lemma sum1252 {R : Type} [CommRing R] (n : ℕ) (i : I → ℕ) (f : I → ℤ)
    (bound : ∀ t, i t<n) (g : ℕ → R) :
    (∑ t, (f t:R)*g (i t)) = ∑ j ∈ range n, (chunk1252 i f j:R)*g j := by
  simp only [chunk1252, Int.cast_sum,sum_mul,sum_filter]
  rw [sum_comm (s:=range n)]
  exact sum_congr rfl fun t _ => by simp [ite_mul,bound t]

lemma coeff1252 (k : ℕ) (i : I → ℕ) (f : I → ℤ)
    (small : ∑ t, |f t| < (2:ℤ)^k) (j : ℕ) : |chunk1252 i f j| < (2:ℤ)^k :=
  (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)).trans_lt small)

lemma group1252 {k n : ℕ} (i : I → ℕ) (f : I → ℤ) (bound : ∀ t,i t<n)
    (small : ∑ t, |f t| < (2:ℤ)^k) (ok : pass1251 k n (∑ t, f t*((2:ℤ)^(k+1))^(i t)))
    (g : ℕ → ℝ) (pos : ∀ j, 0 ≤ g j) : 0 ≤ ∑ t, (f t:ℝ)*g (i t) := by
  have eq := sum1252 n i f bound (fun j => ((2:ℤ)^(k+1))^j)
  simp only [Int.cast_id] at eq
  rw [eq] at ok
  have z := signs1251 (k:=k) (n:=n) (chunk1252 i f) (fun j _ => coeff1252 k i f small j) ok
  rw [sum1252 n i f bound g]
  exact sum_nonneg fun j m => mul_nonneg (by exact_mod_cast z j (mem_range.mp m)) (pos j)

end Gap

open Finset
namespace Gap

abbrev Powers1253 := Fin 4 → ℕ
abbrev Point1253 := Fin 4 → ℝ

def index1253 (s i : Powers1253) := ∑ j,s j*i j

noncomputable def mon1253 (p : Point1253) (d i : Powers1253) :=
  ∏ j,p j^(i j)*(1-p j)^(d j-i j)

def format1253 (s d : Powers1253) (n : ℕ) :=
  (∀ i ≤ d,index1253 s i < n) ∧ Set.InjOn (index1253 s) (Set.Iic d)

lemma monPos1253 {p : Point1253} (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1) (d i : Powers1253) :
    0 ≤ mon1253 p d i :=
  prod_nonneg fun j _ => mul_nonneg (pow_nonneg (hp j).1 _) (pow_nonneg (sub_nonneg.mpr (hp j).2) _)

lemma monMul1253 (p : Point1253) {d e i j : Powers1253} (a : i ≤ d) (b : j ≤ e) :
    mon1253 p (d+e) (i+j)=mon1253 p d i * mon1253 p e j := by
  unfold mon1253
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  simp only [Pi.add_apply,show d k+e k-(i k+j k)=d k-i k+(e k-j k) by
    have ha : i k ≤ d k := a k;have hb : j k ≤ e k := b k;omega,pow_add]
  ring

lemma lift1253 {s d : Powers1253} {n : ℕ} (f : format1253 s d n)
    {p : Point1253} (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1) :
    ∃ g : ℕ → ℝ, (∀ j,0 ≤ g j) ∧ ∀ i ≤ d,g (index1253 s i)=mon1253 p d i := by
  classical
  let g := fun j => if h : ∃ i ≤ d,index1253 s i=j then mon1253 p d h.choose else 0
  refine ⟨g,fun j => ?_,fun i hi => ?_⟩
  · unfold g
    split
    · exact monPos1253 hp _ _
    · exact le_rfl
  · have h : ∃ u ≤ d,index1253 s u=index1253 s i := ⟨i,hi,rfl⟩
    unfold g
    rw [dif_pos h,f.2 h.choose_spec.1 hi h.choose_spec.2]

end Gap

open Finset
namespace Gap

abbrev Code1254 := ℤ × ℤ

def enc1254 (k : ℕ) (s : Powers1253) (p : Point1253) (d : Powers1253)
    (a : Code1254) (x : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (i : I → Powers1253) (f : I → ℤ),
    (∀ t,i t ≤ d) ∧ (∑ t,|f t|) ≤ a.2 ∧
    a.1=(∑ t,f t*((2:ℤ)^(k+1))^(index1253 s (i t))) ∧
    x=(∑ t,(f t:ℝ)*mon1253 p d (i t))

variable {k n : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

theorem certify1254 (fmt : format1253 s d n) (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1)
    (h : enc1254 k s p d a x) (bd : a.2 < 2^k) (ok : pass1251 k n a.1) : 0 ≤ x := by
  obtain ⟨I,inst,i,f,lo,small,val,out⟩ := h
  obtain ⟨g,pos,eq⟩ := lift1253 fmt hp
  rw [val] at ok
  have t := group1252 (fun t => index1253 s (i t)) f (fun t => fmt.1 _ (lo t))
    (small.trans_lt bd) ok g pos
  rw [out]
  simpa only [fun t => eq _ (lo t)] using t

lemma plus1254 (h : enc1254 k s p d a x) (g : enc1254 k s p d b y) :
    enc1254 k s p d (a+b) (x+y) := by
  obtain ⟨I,ii,i,f,l,u,m,r⟩ := h
  obtain ⟨J,jj,j,t,o,v,w,z⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim i j,Sum.elim f t,?_,?_,?_,?_⟩
  · rintro (a|b)
    · exact l a
    · exact o b
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Prod.snd_add] using add_le_add u v
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,m,w]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,r,z]

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

lemma times1255 (h : enc1254 k s p d a x) (g : enc1254 k s p e b y) :
    enc1254 k s p (d+e) (a*b) (x*y) := by
  obtain ⟨I,ii,i,f,l,u,m,r⟩ := h
  obtain ⟨J,jj,j,t,o,v,w,z⟩ := g
  refine ⟨I × J,inferInstance,fun q => i q.1+j q.2,fun q => f q.1*t q.2,
    fun q => add_le_add (l _) (o _),?_,?_,?_⟩
  · have hn : 0 ≤ ∑ j, |t j| := sum_nonneg fun _ _ => abs_nonneg _
    have ha : 0 ≤ a.2 := le_trans (sum_nonneg fun _ _ => abs_nonneg _) u
    simpa only [Fintype.sum_prod_type,abs_mul,Prod.snd_mul,sum_mul_sum] using mul_le_mul u v hn ha
  · rw [Prod.fst_mul,m,w,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [index1253,Pi.add_apply,mul_add,sum_add_distrib,pow_add]
    ring
  · rw [r,z,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [monMul1253 p (l a) (o b),Int.cast_mul]
    ring

def term1255 (k : ℕ) (s i : Powers1253) (z : ℤ) : Code1254 :=
  (z*((2:ℤ)^(k+1))^(index1253 s i), |z|)

lemma termEnc1255 (k : ℕ) (s : Powers1253) (p : Point1253) {d i : Powers1253}
    (hi : i ≤ d) (z : ℤ) :
    enc1254 k s p d (term1255 k s i z) (z*mon1253 p d i) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => z,fun _ => hi,?_,?_,?_⟩ <;> simp [term1255]

def lit1255 (z : ℤ) : Code1254 := (z,|z|)

lemma litEnc1255 (k : ℕ) (s : Powers1253) (p : Point1253) (z : ℤ) :
    enc1254 k s p 0 (lit1255 z) (z:ℝ) := by
  simpa [term1255,lit1255,mon1253,index1253] using
    termEnc1255 k s p (le_refl (0:Powers1253)) z

end Gap

open Finset
namespace Gap

def strides1262 (d : Powers1253) : Powers1253 :=
  ![1, d 0+1, (d 0+1)*(d 1+1), (d 0+1)*(d 1+1)*(d 2+1)]

def width1262 (d : Powers1253) := (d 0+1)*(d 1+1)*(d 2+1)*(d 3+1)

lemma unique1262 {i j a b n : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (e : i+(n+1)*a=j+(n+1)*b) : i=j ∧ a=b := by
  have t := congrArg (· % (n+1)) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i < n+1 by omega),
    Nat.mod_eq_of_lt (show j < n+1 by omega)] at t
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

lemma index1262 (d i : Powers1253) : index1253 (strides1262 d) i =
    i 0+(d 0+1)*(i 1+(d 1+1)*(i 2+(d 2+1)*i 3)) := by
  simp [index1253,strides1262,Fin.sum_univ_succ]
  ring

lemma format1262 (d : Powers1253) : format1253 (strides1262 d) d (width1262 d) := by
  constructor
  · intro i hi
    have le : index1253 (strides1262 d) i ≤ index1253 (strides1262 d) d :=
      sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hi k)
    apply lt_of_le_of_lt le
    rw [index1262]
    unfold width1262
    exact Nat.lt_of_succ_le (by apply le_of_eq;rw [Nat.succ_eq_add_one];ring)
  · intro i hi j hj e
    change i ≤ d at hi
    change j ≤ d at hj
    rw [index1262,index1262] at e
    obtain ⟨a,u⟩ := unique1262 (hi 0) (hj 0) e
    obtain ⟨b,v⟩ := unique1262 (hi 1) (hj 1) u
    obtain ⟨c,w⟩ := unique1262 (hi 2) (hj 2) v
    funext k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact w

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def unit1263 (i : Fin 4) : Powers1253 := fun j => if j=i then 1 else 0

def seg1263 (k : ℕ) (s : Powers1253) (i : Fin 4) (l h : ℤ) : Code1254 :=
  (l+h*((2:ℤ)^(k+1))^(s i), |l|+|h|)

lemma dir1263 (k : ℕ) (s : Powers1253) (p : Point1253) (i : Fin 4) (l h : ℤ) :
    enc1254 k s p (unit1263 i) (seg1263 k s i l h) ((1-p i)*l+p i*h) := by
  have a : mon1253 p (unit1263 i) 0=1-p i := by
    unfold mon1253
    rw [prod_eq_single i]
    · simp [unit1263]
    · intro j _ hj
      simp [unit1263,hj]
    · simp
  have b : mon1253 p (unit1263 i) (unit1263 i)=p i := by
    unfold mon1253
    rw [prod_eq_single i]
    · simp [unit1263]
    · intro j _ hj
      simp [unit1263,hj]
    · simp
  have m : (0:Powers1253) ≤ unit1263 i := fun j => Nat.zero_le _
  have g := plus1254 (termEnc1255 k s p m l) (termEnc1255 k s p (le_refl _) h)
  rw [a,b,mul_comm (l:ℝ),mul_comm (h:ℝ)] at g
  have e : index1253 s (unit1263 i)=s i := by simp [index1253,unit1263]
  have z : index1253 s 0=0 := by simp [index1253]
  simpa only [term1255,e,z,pow_zero,mul_one,Prod.mk_add_mk,seg1263] using g

lemma pow1263 (h : enc1254 k s p d a x) (n : ℕ) :
    enc1254 k s p (n • d) (a^n) (x^n) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero,pow_zero]
    simpa [lit1255,show (1:Code1254)=(1,1) from rfl] using litEnc1255 k s p 1
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact times1255 ih h

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

lemma zero1264 (k : ℕ) (s d : Powers1253) (p : Point1253) :
    enc1254 k s p d 0 0 := by
  refine ⟨Empty,inferInstance,fun _ => d,fun _ => 0,fun _ => le_rfl,?_,?_,?_⟩ <;> simp

lemma scale1264 (c : ℤ) (h : enc1254 k s p d a x) :
    enc1254 k s p d (lit1255 c*a) ((c:ℝ)*x) := by
  simpa only [zero_add] using times1255 (litEnc1255 k s p c) h

def pad1264 (k : ℕ) (s : Powers1253) (j : Fin 4) (m n : ℕ) (a : Code1254) :=
  a*seg1263 k s j 1 1^(n-m)

lemma raise1264 {j : Fin 4} {m n : ℕ} (le : m ≤ n) (h : enc1254 k s p (m • unit1263 j) a x) :
    enc1254 k s p (n • unit1263 j) (pad1264 k s j m n a) x := by
  have t := times1255 h (pow1263 (dir1263 k s p j 1 1) (n-m))
  rw [← add_smul,Nat.add_sub_of_le le,show (1-p j)*(↑(1:ℤ):ℝ)+p j*(↑(1:ℤ):ℝ)=1 by simp,one_pow,mul_one] at t
  exact t

def poly1264 (k : ℕ) (s : Powers1253) (j : Fin 4) (T l h : ℤ) : ℕ → Code1254
  | 0 => 1
  | i+1 => poly1264 k s j T l h i * seg1263 k s j (T-i*l) (T-i*h)

lemma prod1264 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (T l h : ℤ) (m : ℕ) :
    enc1254 k s p (m • unit1263 j) (poly1264 k s j T l h m)
      (∏ i ∈ range m, ((T:ℝ)-i*((1-p j)*l+p j*h))) := by
  induction m with
  | zero =>
    rw [prod_range_zero,zero_smul,poly1264]
    simpa [lit1255,show (1:Code1254)=(1,1) from rfl] using litEnc1255 k s p 1
  | succ m ih =>
    rw [prod_range_succ,poly1264,succ_nsmul]
    have t := times1255 ih (dir1263 k s p j (T-m*l) (T-m*h))
    convert t using 2
    push_cast
    ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def prodCode1265 (k : ℕ) (s : Powers1253) (j : Fin 4) (T l h : ℤ) (m n : ℕ) :=
  pad1264 k s j m n (poly1264 k s j T l h m)

lemma coeff1265 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (T l h : ℤ) (m n : ℕ)
    (le : m ≤ n) (r : ℝ) (hr : (1-p j)*l+p j*h=(T:ℝ)*r) :
    enc1254 k s p (n • unit1263 j) (prodCode1265 k s j T l h m n)
      ((T:ℝ)^m*m.factorial*factor1238 1 r m) := by
  have t := raise1264 le (prod1264 k s p j T l h m)
  simp_rw [hr,show ∀ i : ℕ,(T:ℝ)-i*(T*r)=T*(1-i*r) by intro;ring,prod_mul_distrib,
    prod_const,card_range] at t
  unfold factor1238
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  unfold prodCode1265
  rw [mul_assoc, mul_div_cancel₀ _ hf.ne']
  exact t

lemma normFactor1265 (t r : ℝ) (i : ℕ) :
    factor1238 t (t*r) i = t^i*factor1238 1 r i := by
  unfold factor1238
  simp_rw [show ∀ a : ℕ,t-a*(t*r)=t*(1-a*r) by intro;ring,prod_mul_distrib,prod_const,card_range]
  ring

lemma axis1265 {P t x : ℝ} (h : axis1239 P t x) (T : ℕ) (hT : 0 < T) :
    ∃ r : ℝ, x=t*r ∧ 0 ≤ t ∧ (r ∈ Set.Icc (0:ℝ) (1/T) ∨ ∃ u : ℕ, 0 < u ∧ u < T ∧ r=1/u) := by
  obtain ⟨hx,u,hu,e⟩ := h
  have p : (0:ℝ)<u := by exact_mod_cast hu
  have a : (0:ℝ)<T := by exact_mod_cast hT
  subst t
  refine ⟨1/u,by field_simp,mul_nonneg p.le hx.1,?_⟩
  rcases le_or_gt T u with h|h
  · exact .inl ⟨by positivity,one_div_le_one_div_of_le a (by exact_mod_cast h)⟩
  exact .inr ⟨u,hu,h,rfl⟩

end Gap

open Finset
namespace Gap

noncomputable def tri1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, ∑ i ∈ range (n-j), t^i*w^j*f i j

noncomputable def diag1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1),t^(n-j)*w^j*f (n-j) j

lemma grow1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    tri1268 t w f (n+1) = tri1268 t w f n + diag1268 t w f n := by
  unfold tri1268 diag1268
  rw [sum_range_succ,sum_range_succ (f:=fun j => t^(n-j)*w^j*f (n-j) j),
    ← add_assoc,← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j m => ?_
    have : j<n := mem_range.mp m
    rw [show n+1-j=n-j+1 by omega,sum_range_succ]
  · simp

lemma row1268 (t w : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    diag1268 t w f (n+1) =
    t*diag1268 t w (fun i j => f (i+1) j) n + w^(n+1)*f 0 (n+1) := by
  unfold diag1268
  rw [sum_range_succ,mul_sum]
  congr 1
  · refine sum_congr rfl fun j m => ?_
    have := mem_range.mp m
    rw [show n+1-j=n-j+1 by omega,pow_succ]
    ring
  · simp

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def row1269 (T W : Code1254) (f : ℕ → ℕ → Code1254) : ℕ → ℕ → Code1254
  | 0,i => f i 0
  | n+1,i => T*row1269 T W f n (i+1) + W^(n+1)*f i (n+1)

def tri1269 (T W H : Code1254) (f : ℕ → ℕ → Code1254) : ℕ → Code1254
  | 0 => f 0 0
  | n+1 => H*tri1269 T W H f n + row1269 T W f (n+1) 0

lemma rowEnc1269 {T W : Code1254} {t w : ℝ} (ht : enc1254 k s p e T t)
    (hw : enc1254 k s p e W w) {f : ℕ → ℕ → Code1254} {g : ℕ → ℕ → ℝ}
    (n i : ℕ) (h : ∀ a b, a+b ≤ n → enc1254 k s p d (f (i+a) b) (g (i+a) b)) :
    enc1254 k s p (n • e + d) (row1269 T W f n i)
      (diag1268 t w (fun a b => g (i+a) b) n) := by
  induction n generalizing i with
  | zero =>
    simpa [row1269,diag1268] using h 0 0 le_rfl
  | succ n ih =>
    rw [row1269,row1268]
    have r := ih (i+1) (fun a b l => by rw [add_assoc,add_comm 1];exact h _ _ (by omega))
    have l := times1255 ht r
    rw [← add_assoc,add_comm e,← succ_nsmul] at l
    have right := times1255 (pow1263 hw (n+1)) (h 0 (n+1) (by omega))
    simp only [add_zero] at right
    simp only [add_assoc,add_comm 1] at l
    exact plus1254 l right

lemma triEnc1269 {T W H : Code1254} {t w : ℝ} (ht : enc1254 k s p e T t)
    (hw : enc1254 k s p e W w) (hh : enc1254 k s p e H 1)
    {f : ℕ → ℕ → Code1254} {g : ℕ → ℕ → ℝ}
    (n : ℕ) (h : ∀ i j, i+j ≤ n → enc1254 k s p d (f i j) (g i j)) :
    enc1254 k s p (n • e + d) (tri1269 T W H f n) (tri1268 t w g (n+1)) := by
  induction n with
  | zero => simpa [tri1269,tri1268] using h 0 0 le_rfl
  | succ n ih =>
    rw [tri1269,grow1268 t w g (n+1)]
    have l := times1255 hh (ih (fun i j m => h i j (by omega)))
    rw [one_mul,← add_assoc,add_comm e,← succ_nsmul] at l
    apply plus1254 l
    simpa only [zero_add] using rowEnc1269 (f:=f) (g:=g) ht hw (n+1) 0 (by simpa using h)

end Gap

open Finset
namespace Gap

abbrev Table1270 := ℕ → ℕ → ℤ

def table1270 (m : Fin 4) : Table1270 := fun i j =>
  if 10 < i ∨ 10 < j then 0 else (i:ℤ)*j*matrix1200 m (clip1201 i) (clip1201 j)

def ref1270 (Z : Table1270) (M : Score1181) (D : ℝ) :=
  ∀ i j,(Z i j:ℝ)=D*M i j

lemma tableEq1270 (m : Fin 4) : ref1270 (table1270 m) (mat1227 m) 1 := by
  intro i j
  simp [table1270,mat1227,score1204,apply_ite Int.cast]

def step1270 (b : Bool) (Z : Table1270) : Table1270 :=
  if b then fun i j => Z (i+1) (j+1)-Z i j
  else fun i j => Z (i+1) j+Z i (j+1)-2*Z i j

lemma stepEq1270 {Z : Table1270} {M : Score1181} {D : ℝ} (h : ref1270 Z M D)
    (b : Bool) : ref1270 (step1270 b Z) (delta1232 (if b then 1 else 0) M) D := by
  intro i j
  unfold ref1270 at h
  cases b <;> simp [step1270,delta1232,h] <;> ring

def iter1270 (b : Bool) (Z : Table1270) : ℕ → Table1270
  | 0 => Z
  | n+1 => step1270 b (iter1270 b Z n)

lemma iterEq1270 {Z : Table1270} {M : Score1181} {D : ℝ} (h : ref1270 Z M D)
    (b : Bool) (n : ℕ) :
    ref1270 (iter1270 b Z n) ((delta1232 (if b then 1 else 0))^[n] M) D := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iter1270,Function.iterate_succ_apply']
    exact stepEq1270 ih b

def diff1270 (Z : Table1270) (i j : ℕ) :=
  iter1270 true (iter1270 false Z j) i 0 0

lemma diffEq1270 {Z : Table1270} {M : Score1181} {D : ℝ} (h : ref1270 Z M D)
    (i j : ℕ) :
    (diff1270 Z i j:ℝ)=D*(delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0 :=
  iterEq1270 (iterEq1270 h false j) true i 0 0

end Gap

open Finset
namespace Gap

def mass1272 (n T R : ℕ) := (n+1).factorial*(T*R)^n

def factor1272 (n T R i j : ℕ) :=
  mass1272 n T R / ((i.factorial*j.factorial)*(T*R)^(i+j))

lemma factorEq1272 (n T R i j : ℕ) (l : i+j ≤ n) :
    (factor1272 n T R i j:ℝ)*(T^i*(i.factorial:ℝ))*(T^j*(j.factorial:ℝ))*
    ((R:ℝ)^i*(R:ℝ)^j) = mass1272 n T R := by
  have h : (i.factorial*j.factorial)*(T*R)^(i+j) ∣ mass1272 n T R :=
    mul_dvd_mul ((Nat.factorial_mul_factorial_dvd_factorial_add i j).trans
      (Nat.factorial_dvd_factorial (by omega))) (pow_dvd_pow _ l)
  have e : factor1272 n T R i j*((i.factorial*j.factorial)*(T*R)^(i+j))=mass1272 n T R :=
    Nat.div_mul_cancel h
  have z := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at z
  rw [← z,mul_pow,pow_add,pow_add]
  ring

lemma expr1272 (n : ℕ) (t w u v : ℝ) (M : Score1181) :
    tri1268 t w (fun i j => factor1238 1 u i * factor1238 1 v j *
      (delta1232 1)^[i] ((delta1232 0)^[j] M) 0 0) n =
    expr1238 n t w (t*u) (w*v) M := by
  unfold tri1268 expr1238
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [normFactor1265,normFactor1265];ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def ser1273 (n T R : ℕ) (Z : Table1270) (U V : ℕ → Code1254) (L W H : Code1254) :=
  tri1269 L W H (fun i j => lit1255 ((factor1272 n T R i j:ℤ)*diff1270 Z i j) *
    (U i * V j)) n

def basis1273 (k : ℕ) (s : Powers1253) (p : Point1253) (d : Powers1253)
    (n T : ℕ) (U : ℕ → Code1254) (u : ℝ) :=
  ∀ i ≤ n, enc1254 k s p d (U i) ((T:ℝ)^i*(i.factorial:ℝ)*factor1238 1 u i)

lemma serEq1273 {n T R : ℕ} {Z : Table1270} {M : Score1181} {D : ℝ}
    {U V : ℕ → Code1254} {L W H : Code1254} {t w u v : ℝ} {a b : Powers1253}
    (ref : ref1270 Z M D)
    (hu : basis1273 k s p a n T U u) (hv : basis1273 k s p b n T V v)
    (hl : enc1254 k s p e L (R*t)) (hw : enc1254 k s p e W (R*w)) (hh : enc1254 k s p e H 1) :
    enc1254 k s p (n • e + (a+b)) (ser1273 n T R Z U V L W H)
      (mass1272 n T R*D*expr1238 (n+1) t w (t*u) (w*v) M) := by
  let g := fun i j => ((factor1272 n T R i j:ℤ)*diff1270 Z i j:ℤ)*
    (((T:ℝ)^i*(i.factorial:ℝ)*factor1238 1 u i)*
      ((T:ℝ)^j*(j.factorial:ℝ)*factor1238 1 v j))
  have a1 := triEnc1269 (g:=g) (f:=fun i j => lit1255 ((factor1272 n T R i j:ℤ)*diff1270 Z i j) *
    (U i * V j)) hl hw hh n (fun i j m => scale1264 _ (times1255 (hu i (by omega)) (hv j (by omega))))
  unfold ser1273
  convert a1 using 1
  rw [← expr1272]
  unfold tri1268
  rw [mul_sum]
  refine sum_congr rfl fun j mj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i mi => ?_
  have h : i+j ≤ n := by simp only [mem_range] at *;omega
  unfold g
  simp only [Int.cast_mul,Int.cast_natCast,diffEq1270 ref,mul_pow]
  rw [← factorEq1272 n T R i j h]
  ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def cubic1274 (t w A B C D E F : ℝ) :=
  A+t*B+t^2*C+w^2*D+t^3*E+w^3*F

def aux1274 (n : ℕ) (L W H A B C D E F : Code1254) :=
  H^(n-3) * (H*(H*(H*A+L*B)+(L^2*C+W^2*D))+(L^3*E+W^3*F))

lemma auxEq1274 {n : ℕ} (ge : 3 ≤ n) {L W H A B C D E F : Code1254}
    {t w o r u v l m : ℝ}
    (hl : enc1254 k s p e L t) (hw : enc1254 k s p e W w) (hh : enc1254 k s p e H 1)
    (ha : enc1254 k s p d A o) (hb : enc1254 k s p d B r)
    (hc : enc1254 k s p d C u) (hd : enc1254 k s p d D v)
    (he : enc1254 k s p d E l) (hf : enc1254 k s p d F m) :
    enc1254 k s p (n • e + d) (aux1274 n L W H A B C D E F) (cubic1274 t w o r u v l m) := by
  have x := plus1254 (times1255 hh ha) (times1255 hl hb)
  have y := times1255 hh x
  rw [← add_assoc,← two_nsmul] at y
  have z := times1255 hh (plus1254 y (plus1254 (times1255 (pow1263 hl 2) hc)
    (times1255 (pow1263 hw 2) hd)))
  rw [← add_assoc,add_comm e,← succ_nsmul] at z
  have j := times1255 (pow1263 hh (n-3)) (plus1254 z (plus1254
    (times1255 (pow1263 hl 3) he) (times1255 (pow1263 hw 3) hf)))
  rw [← add_assoc,← add_smul, Nat.sub_add_cancel ge] at j
  simp only [one_pow,one_mul] at j
  unfold aux1274 cubic1274
  convert j using 1
  ring

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def blocks1275 (k : ℕ) (s : Powers1253) (p : Point1253) (d : Powers1253)
    (n T : ℕ) (U X : ℕ → Code1254) (u : ℝ) :=
  basis1273 k s p d n T U u ∧ ∀ i ≤ 2,enc1254 k s p d (X i) ((T*u)^i)

def corr1275 (n : ℕ) (L W H : Code1254) (X Y : ℕ → Code1254)
    (a b c d e f : ℤ) :=
  let Z := X 0*Y 0
  aux1274 n L W H (lit1255 a*Z) (lit1255 b*Z)
    (lit1255 c*(X 1*Y 0)+lit1255 f*Z) (lit1255 d*(X 0*Y 1))
    (lit1255 e*(X 2*Y 0)) (lit1255 e*(X 0*Y 2))

def charge1275 (t w u v : ℝ) (a b c d e f : ℤ) :=
  cubic1274 t w a b (c*u+f) (d*v) (e*u^2) (e*v^2)

lemma corrEq1275 {n T : ℕ} (ge : 3 ≤ n)
    {X Y U V : ℕ → Code1254} {L W H : Code1254} {t w u v : ℝ} {a b : Powers1253}
    (hu : blocks1275 k s p a n T U X u) (hv : blocks1275 k s p b n T V Y v)
    (hl : enc1254 k s p e L t) (hw : enc1254 k s p e W w) (hh : enc1254 k s p e H 1)
    (A B C D E F : ℤ) :
    enc1254 k s p (n • e + (a+b)) (corr1275 n L W H X Y A B C D E F)
      (charge1275 t w (T*u) (T*v) A B C D E F) := by
  have g (i j) (l : i ≤ 2) (r : j ≤ 2) := times1255 (hu.2 i l) (hv.2 j r)
  have z := g 0 0 (by decide) (by decide)
  have h := auxEq1274 ge hl hw hh (scale1264 A z) (scale1264 B z)
    (plus1254 (scale1264 C (g 1 0 (by decide) (by decide))) (scale1264 F z))
    (scale1264 D (g 0 1 (by decide) (by decide)))
    (scale1264 E (g 2 0 (by decide) (by decide)))
    (scale1264 E (g 0 2 (by decide) (by decide)))
  simpa only [corr1275,charge1275,pow_zero,pow_one,mul_one,one_mul] using h

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def vec1276 (k : ℕ) (s : Powers1253) (j : Fin 4) (n T : ℕ) (l h : ℤ) (i : ℕ) :=
  prodCode1265 k s j T l h i n

def pow1276 (k : ℕ) (s : Powers1253) (j : Fin 4) (n : ℕ) (l h : ℤ) (i : ℕ) :=
  pad1264 k s j i n (seg1263 k s j l h ^ i)

lemma bank1276 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (n T : ℕ)
    (l h : ℤ) (hn : 2 ≤ n) (r : ℝ) (hr : (1-p j)*l+p j*h=(T:ℝ)*r) :
    blocks1275 k s p (n • unit1263 j) n T (vec1276 k s j n T l h)
      (pow1276 k s j n l h) r := by
  constructor
  · intro i hi
    have hh := coeff1265 k s p j T l h i n hi r (by simpa using hr)
    simpa only [Int.cast_natCast,vec1276] using hh
  intro i hi
  rw [← hr]
  exact raise1264 (hi.trans hn) (pow1263 (dir1263 k s p j l h) i)

def accept1276 (k n : ℕ) (a : Code1254) : Prop :=
  a.2 < 2^k ∧ pass1251 k n a.1

lemma valid1276 {n : ℕ} (fmt : format1253 s d n) (hp : ∀ j,p j ∈ Set.Icc (0:ℝ) 1)
    (h : enc1254 k s p d a x) (ok : accept1276 k n a) : 0 ≤ x :=
  certify1254 fmt hp h ok.1 ok.2

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def total1277 (n T R : ℕ) (Z : Table1270) (U V X Y : ℕ → Code1254)
    (L W H : Code1254) (m A B C D E F : ℤ) :=
  lit1255 m * ser1273 n T R Z U V L W H + corr1275 n L W H X Y A B C D E F

lemma totalEq1277 {n T R : ℕ} (ge : 3 ≤ n) {Z : Table1270} {M : Score1181} {J : ℝ}
    {X Y U V : ℕ → Code1254} {L W H : Code1254} {t w u v : ℝ} {a b : Powers1253}
    (ref : ref1270 Z M J)
    (hu : blocks1275 k s p a n T U X u) (hv : blocks1275 k s p b n T V Y v)
    (hl : enc1254 k s p e L (R*t)) (hw : enc1254 k s p e W (R*w)) (hh : enc1254 k s p e H 1)
    (m A B C D E F : ℤ) :
    enc1254 k s p (n • e + (a+b)) (total1277 n T R Z U V X Y L W H m A B C D E F)
      (m*(mass1272 n T R*J*expr1238 (n+1) t w (t*u) (w*v) M) +
       charge1275 (R*t) (R*w) (T*u) (T*v) A B C D E F) :=
  plus1254 (scale1264 m (serEq1273 ref hu.1 hv.1 hl hw hh))
    (corrEq1275 ge hu hv hl hw hh A B C D E F)

end Gap

open Finset
namespace Gap

lemma part1279 {l h r : ℝ} (m : r ∈ Set.Icc l h) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, (1-a)*l+a*h=r := by
  obtain ⟨hl,hh⟩ := m
  rcases (hl.trans hh).eq_or_lt with b|b
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have t := sub_pos.mpr b
  refine ⟨(r-l)/(h-l),⟨div_nonneg (by linarith) t.le,(div_le_one t).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

end Gap

open Finset
namespace Gap

lemma quot1280 {d n : ℕ} (h : d ∣ n) :
    (((n:ℤ)/(d:ℤ):ℤ):ℝ)*(d:ℝ)=n := by
  have t : (d:ℤ) ∣ (n:ℤ) := by exact_mod_cast h
  exact_mod_cast Int.ediv_mul_cancel t

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def prod1285 (T : ℕ) (l : ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => prod1285 T l i * (T-i*l)

lemma prodEq1285 (T : ℕ) (l : ℤ) (u : ℝ) (eq : (l:ℝ)=T*u) (i : ℕ) :
    (prod1285 T l i:ℝ) = (T:ℝ)^i*(i.factorial:ℝ)*factor1238 1 u i := by
  have g : (prod1285 T l i:ℝ) = ∏ j ∈ range i, ((T:ℝ)-j*(T*u)) := by
    induction i with
    | zero => simp [prod1285]
    | succ i ih =>
      rw [prod1285,prod_range_succ]
      push_cast
      rw [ih,eq]
  rw [g]
  simp_rw [show ∀ j : ℕ,(T:ℝ)-j*(T*u)=T*(1-j*u) by intro;ring,prod_mul_distrib,
    prod_const,card_range]
  unfold factor1238
  have hf : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [mul_assoc,mul_div_cancel₀ _ hf.ne']

def vec1285 (k : ℕ) (s : Powers1253) (j : Fin 4) (n T : ℕ) (l h : ℤ) (i : ℕ) :=
  if l=h then lit1255 (prod1285 T l i) else vec1276 k s j n T l h i

def pow1285 (k : ℕ) (s : Powers1253) (j : Fin 4) (n : ℕ) (l h : ℤ) (i : ℕ) :=
  if l=h then lit1255 (l^i) else pow1276 k s j n l h i

def deg1285 (j : Fin 4) (n : ℕ) (l h : ℤ) : Powers1253 :=
  if l=h then 0 else n • unit1263 j

lemma bank1285 (k : ℕ) (s : Powers1253) (p : Point1253) (j : Fin 4) (n T : ℕ)
    (l h : ℤ) (hn : 2 ≤ n) (r : ℝ) (hr : (1-p j)*l+p j*h=(T:ℝ)*r) :
    blocks1275 k s p (deg1285 j n l h) n T (vec1285 k s j n T l h)
      (pow1285 k s j n l h) r := by
  unfold vec1285 pow1285
  by_cases q : l=h
  · subst h
    have e : (l:ℝ)=T*r := by linarith
    simp only [deg1285,if_true]
    constructor
    · intro i _
      rw [← prodEq1285 T l r e]
      exact litEnc1255 _ _ _ _
    intro i _
    rw [← e,← Int.cast_pow]
    exact litEnc1255 _ _ _ _
  · simpa only [deg1285,if_neg q] using bank1276 k s p j n T l h hn r hr

end Gap

open Finset
namespace Gap

variable {k : ℕ} {s d e : Powers1253} {p : Point1253} {a b : Code1254} {x y : ℝ}

def deg1286 (n : ℕ) (l h i j : ℤ) := n • unit1263 2 + (deg1285 0 n l h+deg1285 1 n i j)

def direct1286 (k n T R : ℕ) (Z : Table1270) (P l h i j r w m A B C D E F : ℤ) :=
  let s := strides1262 (deg1286 n l h i j)
  total1277 n T R Z (vec1285 k s 0 n T l h) (vec1285 k s 1 n T i j)
    (pow1285 k s 0 n l h) (pow1285 k s 1 n i j)
    (seg1263 k s 2 r w) (seg1263 k s 2 (P-r) (P-w)) (seg1263 k s 2 1 1)
    m A B C D E F

lemma directEq1286 {n T R : ℕ} (ge : 3 ≤ n) {Z : Table1270} {M : Score1181} {J : ℝ}
    {t w u v : ℝ} (ref : ref1270 Z M J)
    (P l h i j r z m A B C D E F : ℤ)
    (hu : (1-p 0)*l+p 0*h=(T:ℝ)*u) (hv : (1-p 1)*i+p 1*j=(T:ℝ)*v)
    (ht : (1-p 2)*r+p 2*z=(R:ℝ)*t) (hw : (R:ℝ)*(t+w)=P) :
    enc1254 k (strides1262 (deg1286 n l h i j)) p (deg1286 n l h i j)
      (direct1286 k n T R Z P l h i j r z m A B C D E F)
      (m*(mass1272 n T R*J*expr1238 (n+1) t w (t*u) (w*v) M) +
       charge1275 (R*t) (R*w) (T*u) (T*v) A B C D E F) := by
  let s := strides1262 (deg1286 n l h i j)
  have a := dir1263 k s p 2 r z
  have b := dir1263 k s p 2 (P-r) (P-z)
  have c := dir1263 k s p 2 1 1
  rw [ht] at a
  push_cast at b c
  rw [show (1-p 2)*(P-r:ℝ)+p 2*(P-z:ℝ)=R*w by linear_combination -ht-hw] at b
  rw [show (1-p 2)*1+p 2*1=1 by ring] at c
  exact totalEq1277 ge ref (bank1285 k s p 0 n T l h (by omega) u hu)
    (bank1285 k s p 1 n T i j (by omega) v hv) a b c m A B C D E F

end Gap

open Finset
namespace Gap

lemma box1287 {k n T R : ℕ} (ge : 3 ≤ n) {Z : Table1270} {M : Score1181} {J : ℝ}
    {t w u v : ℝ} (ref : ref1270 Z M J)
    {P l h i j r z m A B C D E F : ℤ}
    (hu : (T:ℝ)*u ∈ Set.Icc (l:ℝ) h) (hv : (T:ℝ)*v ∈ Set.Icc (i:ℝ) j)
    (ht : (R:ℝ)*t ∈ Set.Icc (r:ℝ) z) (hw : (R:ℝ)*(t+w)=P)
    (ok : accept1276 k (width1262 (deg1286 n l h i j)) (direct1286 k n T R Z P l h i j r z m A B C D E F)) :
    0 ≤ m*(mass1272 n T R*J*expr1238 (n+1) t w (t*u) (w*v) M) +
       charge1275 (R*t) (R*w) (T*u) (T*v) A B C D E F := by
  obtain ⟨a,ma,ea⟩ := part1279 hu
  obtain ⟨b,mb,eb⟩ := part1279 hv
  obtain ⟨c,mc,ec⟩ := part1279 ht
  let p : Point1253 := ![a,b,c,0]
  have hp (x) : p x ∈ Set.Icc (0:ℝ) 1 := by
    fin_cases x
    · exact ma
    · exact mb
    · exact mc
    · exact ⟨le_refl 0,zero_le_one⟩
  exact valid1276 (format1262 _) hp (directEq1286 ge ref P l h i j r z m A B C D E F ea eb ec hw) ok

def shift1287 (q : ℕ) (b : Bool) (Z : Table1270) : ℕ → Table1270
  | 0 => Z
  | n+1 => fun i j => q * shift1287 q b Z n i j + step1270 b (shift1287 q b Z n) i j

lemma shiftEq1287 {Z : Table1270} {M : Score1181} {J : ℝ} (h : ref1270 Z M J)
    (q : ℕ) (p : 0 < q) (b : Bool) (n : ℕ) :
    ref1270 (shift1287 q b Z n) ((act1181 (1/q) (if b then 1 else 0))^[n] M) (q^n*J) := by
  induction n with
  | zero => simpa [shift1287] using h
  | succ n ih =>
    intro i j
    rw [shift1287,Function.iterate_succ_apply',expand1232,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,ih,stepEq1270 ih b]
    have hn : (0:ℝ)<q := by exact_mod_cast p
    rw [pow_succ]
    field_simp

def cap1287 (q : ℕ) (m : Fin 4) (c d : ℕ) :=
  shift1287 q false (shift1287 q true (table1270 m) c) d

lemma capEq1287 (q : ℕ) (p : 0 < q) (m : Fin 4) (c d : ℕ) :
    ref1270 (cap1287 q m c d) (cap1240 (1/q) c d (mat1227 m)) ((q:ℝ)^(c+d)) := by
  rw [pow_add,mul_comm]
  simpa [cap1287,cap1240] using shiftEq1287 (shiftEq1287 (tableEq1270 m) q p true c) q p false d

end Gap

open Finset
namespace Gap

def count1288 (c d : ℕ) : ℤ := 5-c-d

def den1288 (n c d : ℕ) : ℤ := mass1272 n 60 5 * 5^(c+d)

def base1288 (n c d : ℕ) (m : Fin 4) (f g e z N : ℤ) :=
  let D := den1288 n c d
  let r := count1288 c d
  450000*D*N - 450000*(D/39916800)*norm1207 m*143 -
    90000*(5^(c+d)*60^n)*100*norm1207 m*(4*r)^(n+1) -
    3600*D*((5*c-(c+d:ℤ))*(5*f+g)+5*(z*(c+d:ℤ)-e*c*c))-1

def sum1288 (k n c d : ℕ) (m : Fin 4) (f g e z N l h i j r w : ℤ) :=
  let D := den1288 n c d
  direct1286 k n 60 5 (cap1287 5 m c d) (count1288 c d) l h i j r w (-450000)
    (base1288 n c d m f g e z N) (-18000*(5*f-2*e*c)*D)
    (-300*(g-f+z)*D) (300*(f-z)*D) (D*g) (18000*D*e)

def pass1288 (k n c d : ℕ) (m : Fin 4) (f g e z N l h i j r w : ℤ) :=
  accept1276 k (width1262 (deg1286 n l h i j)) (sum1288 k n c d m f g e z N l h i j r w)

lemma denEq1288 (n c d : ℕ) :
    (den1288 n c d:ℝ)=mass1272 n 60 5*(5:ℝ)^(c+d) := by
  simp [den1288]

lemma quot1288 (n c d : ℕ) (ge : 10 ≤ n) :
    (((den1288 n c d)/39916800:ℤ):ℝ)*39916800=(den1288 n c d:ℝ) := by
  have a : (39916800:ℕ) ∣ mass1272 n 60 5 :=
    (show 39916800=Nat.factorial 11 by decide) ▸
    (Nat.factorial_dvd_factorial (show 11 ≤ n+1 by omega)).trans (dvd_mul_right _ _)
  have b : (39916800:ℤ) ∣ den1288 n c d := dvd_mul_of_dvd_left (by exact_mod_cast a) _
  exact_mod_cast Int.ediv_mul_cancel b

end Gap

open Finset
namespace Gap

def low1290 (i : ℕ) : ℤ := if i=0 then 0 else if i=5 then 3 else 60/(i:ℤ)
def hi1290 (i : ℕ) : ℤ := if i=0 ∨ i=5 then 12 else 60/(i:ℤ)
def left1290 (i : ℕ) := if i=0 then 5 else i
def start1290 (c d j : ℕ) : ℤ := max 0 (count1288 c d-left1290 j)
def stop1290 (c d i : ℕ) : ℤ := min (count1288 c d) (left1290 i)
def up1290 (j : ℕ) : ℤ := if j=0 then 3 else hi1290 j
def order1290 (b : ℕ) := if b=0 then 22 else if b=1 then 20 else if b=2 then 17 else
  if b=3 then 14 else 11

def row1290 (m : Fin 4) (f g e z N : ℤ) (c d : ℕ) :=
  ∀ a : Fin 5, ∀ b : Fin 6, start1290 c d b ≤ stop1290 c d a →
    pass1288 419 (order1290 (c+d)) c d m f g e z N
      (low1290 a) (hi1290 a) (low1290 b) (up1290 b) (start1290 c d b) (stop1290 c d a)

lemma orderEq1290 (b : ℕ) : 10 ≤ order1290 b := by
  unfold order1290
  split_ifs <;> decide
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_0_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_0_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_1_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_0_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_1_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_2_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_0_3 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 3 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_1_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_2_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_3_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 3 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_0_4 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 4 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_1_3 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 3 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_2_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_3_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 3 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_4_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 4 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_0_5 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 0 5 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_1_4 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 1 4 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_2_3 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 2 3 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_3_2 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 3 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_4_1 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 4 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells0_5_0 : row1290 0 (-201643020) (-567661670) 394403936 310001494 0 5 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap

lemma rate1292 (n c d : ℕ) (r A : ℝ) :
    450000*(den1288 n c d:ℝ)*rem1235 (n+1) r A =
    90000*(5^(c+d)*60^n)*A*(4*(5*r))^(n+1) := by
  rw [denEq1288]
  unfold mass1272 rem1235
  push_cast
  have hp : (0:ℝ)<(n+1).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  rw [show (300:ℝ)=60*5 by norm_num]
  simp only [mul_pow,pow_succ]
  ring

lemma fee1292 (n c d : ℕ) (ge : 10 ≤ n) (m : Fin 4) :
    450000*(den1288 n c d:ℝ)*err1227 m =
    450000*(((den1288 n c d)/39916800:ℤ):ℝ)*norm1207 m*143 := by
  unfold err1227 fee1204
  linear_combination -(450000*(norm1207 m:ℝ)*143/39916800)*quot1288 n c d ge

noncomputable def fixed1292 (c d f g e z : ℝ) :=
  c*tax1226 f g (1/5) 1 + d*tax1226 f g (1/5) 0 +
    z*((c+d)*(1/5)^2) - e*(c*(1/5))^2

lemma fixedEq1292 (c d f g e z : ℝ) :
    125*fixed1292 c d f g e z =
    (5*c-(c+d))*(5*f+g)+5*(z*(c+d)-e*c*c) := by
  unfold fixed1292 tax1226
  ring

end Gap

open Finset
namespace Gap

lemma baseEq1293 (n c d : ℕ) (ge : 10 ≤ n) (m : Fin 4) (f g e z N : ℤ)
    (r : ℝ) (hr : 5*r=count1288 c d) :
    (base1288 n c d m f g e z N:ℝ) =
    -450000*(den1288 n c d:ℝ)*(rem1235 (n+1) r (100*(norm1207 m:ℝ))+
      (err1227 m-N)+fixed1292 c d f g e z)-1 := by
  have a := rate1292 n c d r (100*(norm1207 m:ℝ))
  rw [hr] at a
  unfold base1288
  dsimp only
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_ofNat,
    Int.cast_natCast]
  linear_combination a + fee1292 n c d ge m +
    3600*(den1288 n c d:ℝ)*fixedEq1292 c d f g e z

lemma tax1293 (c d t w u v f g e z A D B : ℝ)
    (r : A = -450000*D*(B+fixed1292 c d f g e z)-1) :
    cubic1274 (5*t) (5*w) A (-18000*(5*f-2*e*c)*D)
      (-300*(g-f+z)*D*(60*u)+18000*D*e) (300*(f-z)*D*(60*v))
      (D*g*(60*u)^2) (D*g*(60*v)^2) =
    -450000*D*(B+(c*tax1226 f g (1/5) 1+d*tax1226 f g (1/5) 0+
      t*(1-t*u)*(f+g*(t*u))+w*(0-w*v)*(f+g*(w*v)))+
      z*((c+d)*(1/5)^2+t*(t*u)+w*(w*v))-e*(c*(1/5)+t)^2)-1 := by
  rw [r]
  unfold cubic1274 fixed1292 tax1226
  ring

end Gap

open Finset
namespace Gap
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_0_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_0_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_1_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_0_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_1_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_2_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_0_3 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 3 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_1_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_2_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_3_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 3 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_0_4 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 4 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_1_3 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 3 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_2_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_3_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 3 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_4_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 4 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_0_5 : row1290 1 (-437457) (-1007968) 0 427258 31189 0 5 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_1_4 : row1290 1 (-437457) (-1007968) 0 427258 31189 1 4 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_2_3 : row1290 1 (-437457) (-1007968) 0 427258 31189 2 3 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_3_2 : row1290 1 (-437457) (-1007968) 0 427258 31189 3 2 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_4_1 : row1290 1 (-437457) (-1007968) 0 427258 31189 4 1 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cells1_5_0 : row1290 1 (-437457) (-1007968) 0 427258 31189 5 0 := by
  unfold row1290 pass1288 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap

def target1295 (n c d : ℕ) (m : Fin 4) (f g e z N : ℤ) (t w u v : ℝ) :=
  expr1238 (n+1) t w (t*u) (w*v) (cap1240 (1/5) c d (mat1227 m)) +
    rem1235 (n+1) (t+w) (100*(norm1207 m:ℝ))+(err1227 m-N) +
    (c*tax1226 f g (1/5) 1+d*tax1226 f g (1/5) 0+
      t*(1-t*u)*(f+g*(t*u))+w*(0-w*v)*(f+g*(w*v)))+
    z*((c+d:ℝ)*(1/5)^2+t*(t*u)+w*(w*v))-e*(c*(1/5:ℝ)+t)^2 < 0

lemma inside1295 {k n c d : ℕ} (ge : 10 ≤ n) {m : Fin 4} {f g e z N l h i j r y : ℤ}
    (ok : pass1288 k n c d m f g e z N l h i j r y)
    {t w u v : ℝ} (ht : 5*t ∈ Set.Icc (r:ℝ) y) (hw : 5*(t+w)=count1288 c d)
    (hu : 60*u ∈ Set.Icc (l:ℝ) h) (hv : 60*v ∈ Set.Icc (i:ℝ) j) :
    target1295 n c d m f g e z N t w u v := by
  unfold pass1288 sum1288 at ok
  have b := box1287 (by omega : 3 ≤ n) (capEq1287 5 (by decide) m c d)
    (u:=u) (v:=v) (t:=t) (w:=w) (by simpa using hu) (by simpa using hv)
    (by simpa using ht) (by simpa using hw) ok
  unfold charge1275 at b
  simp only [Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat,
    Int.cast_natCast] at b
  have eq := tax1293 c d t w u v f g e z _ _ _ (baseEq1293 n c d ge m f g e z N (t+w) hw)
  rw [eq,← denEq1288] at b
  have hn : (0:ℝ) ≤ den1288 n c d := by rw [denEq1288];positivity
  unfold target1295
  by_contra! h
  linarith only [b,mul_nonneg hn h]

end Gap

open Finset
namespace Gap

lemma pick1296 {t x : ℝ} (a : axis1239 (1/5) t x) (le : t ≤ 1) :
    ∃ r : ℝ, x=t*r ∧ ∃ i : Fin 5, 5*t ≤ left1290 i ∧
      60*r ∈ Set.Icc (low1290 i:ℝ) (hi1290 i) := by
  obtain ⟨r,e,h,v⟩ := axis1265 a 5 (by decide)
  refine ⟨r,e,?_⟩
  rcases v with v|⟨i,hi,lt,g⟩
  · obtain ⟨l,u⟩ := v
    refine ⟨0,?_⟩
    norm_num [Set.mem_Icc,low1290,hi1290,left1290] at *
    exact ⟨by linarith,by linarith,by linarith⟩
  have b := a.1.2
  rw [e,g] at b
  refine ⟨⟨i,lt⟩,?_⟩
  have cases : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;>
    norm_num [g,Set.mem_Icc,low1290,hi1290,left1290] at b ⊢ <;> linarith

lemma split1296 {v w : ℝ} (j : Fin 5) (b : 5*w ≤ left1290 j)
    (a : 60*v ∈ Set.Icc (low1290 j:ℝ) (hi1290 j)) :
    ∃ i : Fin 6, 5*w ≤ left1290 i ∧ 60*v ∈ Set.Icc (low1290 i:ℝ) (up1290 i) := by
  by_cases z : j.val=0
  · rw [z] at b a
    norm_num [Set.mem_Icc,low1290,hi1290,left1290] at a b
    rcases le_total (60*v) 3 with h|h
    · refine ⟨0,?_⟩
      norm_num [Set.mem_Icc,low1290,up1290,left1290]
      exact ⟨b,a.1,h⟩
    · refine ⟨5,?_⟩
      norm_num [Set.mem_Icc,low1290,up1290,left1290,hi1290]
      exact ⟨b,h,a.2⟩
  refine ⟨⟨j.val,by omega⟩,b,?_⟩
  simpa only [up1290,if_neg z]

end Gap

open Finset
namespace Gap

lemma rowEq1297 {m : Fin 4} {f g e z N : ℤ} {c d : ℕ} (a : row1290 m f g e z N c d) :
    major1240 (1/5) 1 (mat1227 m) (err1227 m-N) f g e z (100*(norm1207 m:ℝ))
      c d (order1290 (c+d)+1) := by
  intro t w x y b h s
  have ht := (axis1265 b 1 (by decide)).choose_spec.2.1
  have hw := (axis1265 h 1 (by decide)).choose_spec.2.1
  have pos : 0 ≤ (c+d:ℝ)*(1/5) := by positivity
  obtain ⟨u,rfl,i,lt,hu⟩ := pick1296 b (by linarith)
  obtain ⟨v,rfl,j,lw,hv⟩ := pick1296 h (by linarith)
  obtain ⟨j,lw,hv⟩ := split1296 j lw hv
  have eq : 5*(t+w)=count1288 c d := by
    unfold count1288
    push_cast
    linarith
  have box : 5*t ∈ Set.Icc (start1290 c d j:ℝ) (stop1290 c d i) := by
    simp only [Set.mem_Icc,start1290,stop1290,Int.cast_max,Int.cast_min,Int.cast_zero,
      Int.cast_sub,Int.cast_natCast,max_le_iff,le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,lt⟩
  have valid : start1290 c d j ≤ stop1290 c d i := by exact_mod_cast box.1.trans box.2
  exact inside1295 (orderEq1290 _) (a i j valid) box eq hu hv

lemma allLow1297 {m : Fin 4} {f g e z N : ℤ}
    (a : ∀ c d : ℕ, c+d ≤ 5 → row1290 m f g e z N c d) : plain1243 m f g e z N := by
  intro c d h _
  exact ⟨_,rowEq1297 (a c d h)⟩

end Gap

open Finset
namespace Gap

set_option maxHeartbeats 1500000 in
theorem light1299 : light1227 := by
  constructor
  · have law : ∀ c d, c+d ≤ 5 → row1290 0 (-201643020) (-567661670) 394403936 310001494 0 c d := by
      intro c d h
      have cs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
      rcases cs with rfl|rfl|rfl|rfl|rfl|rfl
      · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
        rcases ds with rfl|rfl|rfl|rfl|rfl|rfl
        · exact cells0_0_0
        · exact cells0_0_1
        · exact cells0_0_2
        · exact cells0_0_3
        · exact cells0_0_4
        · exact cells0_0_5
      · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
        rcases ds with rfl|rfl|rfl|rfl|rfl
        · exact cells0_1_0
        · exact cells0_1_1
        · exact cells0_1_2
        · exact cells0_1_3
        · exact cells0_1_4
      · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
        rcases ds with rfl|rfl|rfl|rfl
        · exact cells0_2_0
        · exact cells0_2_1
        · exact cells0_2_2
        · exact cells0_2_3
      · have ds : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases ds with rfl|rfl|rfl
        · exact cells0_3_0
        · exact cells0_3_1
        · exact cells0_3_2
      · have ds : d=0 ∨ d=1 := by omega
        rcases ds with rfl|rfl
        · exact cells0_4_0
        · exact cells0_4_1
      · have ds : d=0 := by omega
        rcases ds with rfl
        · exact cells0_5_0
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using plain1243_ok (allLow1297 law)
  · have law : ∀ c d, c+d ≤ 5 → row1290 1 (-437457) (-1007968) 0 427258 31189 c d := by
      intro c d h
      have cs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
      rcases cs with rfl|rfl|rfl|rfl|rfl|rfl
      · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
        rcases ds with rfl|rfl|rfl|rfl|rfl|rfl
        · exact cells1_0_0
        · exact cells1_0_1
        · exact cells1_0_2
        · exact cells1_0_3
        · exact cells1_0_4
        · exact cells1_0_5
      · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
        rcases ds with rfl|rfl|rfl|rfl|rfl
        · exact cells1_1_0
        · exact cells1_1_1
        · exact cells1_1_2
        · exact cells1_1_3
        · exact cells1_1_4
      · have ds : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
        rcases ds with rfl|rfl|rfl|rfl
        · exact cells1_2_0
        · exact cells1_2_1
        · exact cells1_2_2
        · exact cells1_2_3
      · have ds : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases ds with rfl|rfl|rfl
        · exact cells1_3_0
        · exact cells1_3_1
        · exact cells1_3_2
      · have ds : d=0 ∨ d=1 := by omega
        rcases ds with rfl|rfl
        · exact cells1_4_0
        · exact cells1_4_1
      · have ds : d=0 := by omega
        rcases ds with rfl
        · exact cells1_5_0
    simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero] using plain1243_ok (allLow1297 law)
end Gap

open Finset
namespace Gap

def act1302 (x : ℤ) (b : Bool) (Z : Table1270) : Table1270 :=
  fun i j => 100*Z i j+x*step1270 b Z i j

def rep1302 (x : ℤ) (b : Bool) (Z : Table1270) : ℕ → Table1270
  | 0 => Z
  | n+1 => act1302 x b (rep1302 x b Z n)

def board1302 (m : Fin 4) (P : ℤ) (c d : ℕ) (b : ℤ) (a : Bool) :=
  rep1302 P false (rep1302 P true (act1302 b a (table1270 m)) c) d

def degree1302 (n : ℕ) (l h i j : ℤ) :=
  unit1263 3 + (n • (unit1263 2+unit1263 3) + (deg1285 0 n l h + deg1285 1 n i j))

def left1302 (P : ℤ) (c d : ℕ) (b : ℤ) := 100-b-(c+d:ℤ)*P

def value1302 (k n T W : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H l h i j r w F G E J b : ℤ) :=
  let s := strides1262 (degree1302 n l h i j)
  let R := 100*W
  let D : ℤ := mass1272 n T R * 100^(c+d+1)
  let Q : ℤ := 1000000*(T:ℤ)^2*(R:ℤ)^3
  let q := left1302 P c d L
  let x := seg1263 k s 3 q (left1302 P c d H)
  let y := seg1263 k s 3 1 1
  let pay := ((if a then 100 else 0)-b)*E
  let b0 := -1 - Q*(D/39916800)*143*norm1207 m -
    Q*100^(c+d+1)*((T:ℤ)*W)^n*(4*q)^(n+1)*3*norm1207 m -
    D*(T:ℤ)^2*(R:ℤ)^3*(10000*pay+25*max 0 J*(H-L)^2+
      (100*c-(c+d:ℤ)*P)*(100*F*P+G*P^2))
  total1277 n T R (board1302 m P c d b a)
    (vec1285 k s 0 n T l h) (vec1285 k s 1 n T i j)
    (pow1285 k s 0 n l h) (pow1285 k s 1 n i j)
    (seg1263 k s 2 r w*x) (seg1263 k s 2 (W-r) (W-w)*x) (seg1263 k s 2 1 1*y)
    (-Q) b0 (-1000000*D*T^2*R^2*F)
    (-1000000*D*T*R*(G-F)) (1000000*D*T*R*F) (1000000*D*G) 0

def test1302 (k n T W : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H l h i j r w F G E U V J : ℤ) :=
  let s := strides1262 (degree1302 n l h i j)
  let atb := fun b => value1302 k n T W m P c d a L H l h i j r w
    (F+U*b) (G+V*b) (E+J*b) (100*J) b
  accept1276 k (width1262 (degree1302 n l h i j))
    (seg1263 k s 3 1 0 * atb L + seg1263 k s 3 0 1 * atb H)

end Gap

open Finset
namespace Gap

noncomputable def head1304 (m : Fin 4) (P : ℤ) (c d : ℕ) (b : ℝ) (a : Bool) :=
  cap1240 (P/100) c d (act1181 (b/100) (if a then 1 else 0) (mat1227 m))

lemma actEq1304 {Z : Table1270} {M : Score1181} {J : ℝ} (h : ref1270 Z M J) (x : ℤ) (a : Bool) :
    ref1270 (act1302 x a Z) (act1181 (x/100) (if a then 1 else 0) M) (100*J) := by
  intro i j
  unfold act1302
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,h,stepEq1270 h a,expand1232]
  push_cast
  ring

lemma repEq1304 {Z : Table1270} {M : Score1181} {J : ℝ} (h : ref1270 Z M J)
    (x : ℤ) (a : Bool) (n : ℕ) :
    ref1270 (rep1302 x a Z n) ((act1181 (x/100) (if a then 1 else 0))^[n] M) (100^n*J) := by
  induction n with
  | zero => simpa [rep1302] using h
  | succ n ih =>
    rw [rep1302,Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact actEq1304 ih x a

lemma boardEq1304 (m : Fin 4) (P : ℤ) (c d : ℕ) (b : ℤ) (a : Bool) :
    ref1270 (board1302 m P c d b a) (head1304 m P c d b a) (100^(c+d+1)) := by
  rw [pow_succ,pow_add,mul_comm (100^c:ℝ),mul_assoc]
  simpa [board1302,head1304,cap1240] using
    repEq1304 (repEq1304 (actEq1304 (tableEq1270 m) b a) P true c) P false d

end Gap

open Finset
namespace Gap

noncomputable def mix1305 (r : ℝ) (M N : Score1181) : Score1181 :=
  fun i j => blend1184 (M i j) (N i j) r

lemma iter1305 (r : ℝ) (M N : Score1181) (f : Score1181 → Score1181)
    (h : ∀ A B, f (mix1305 r A B)=mix1305 r (f A) (f B)) (i : ℕ) :
    f^[i] (mix1305 r M N)=mix1305 r (f^[i] M) (f^[i] N) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,h]

lemma headEq1305 (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool) (L H r : ℝ) :
    head1304 m P c d (blend1184 L H r) a =
    mix1305 r (head1304 m P c d L a) (head1304 m P c d H a) := by
  have b (x y : ℝ) (M N : Score1181) (n : ℕ) :
      (act1181 x y)^[n] (mix1305 r M N)=mix1305 r ((act1181 x y)^[n] M) ((act1181 x y)^[n] N) := by
    apply iter1305
    intro A B
    funext i j
    unfold act1181 mix1305 blend1184
    ring
  have h (x : ℝ) (M : Score1181) : act1181 (blend1184 L H r/100) x M =
      mix1305 r (act1181 (L/100) x M) (act1181 (H/100) x M) := by
    funext i j
    unfold mix1305 act1181 blend1184
    ring
  unfold head1304 cap1240
  rw [h,b,b]

lemma exprEq1305 (k : ℕ) (t w x y r : ℝ) (M N : Score1181) :
    expr1238 k t w x y (mix1305 r M N) =
    blend1184 (expr1238 k t w x y M) (expr1238 k t w x y N) r := by
  have h (a : ℝ) (A B : Score1181) (i : ℕ) :
      (delta1232 a)^[i] (mix1305 r A B) =
      mix1305 r ((delta1232 a)^[i] A) ((delta1232 a)^[i] B) := by
    apply iter1305
    intro F G
    funext u v
    unfold delta1232 mix1305 blend1184
    ring
  have b (a u v : ℝ) : a*blend1184 u v r=blend1184 (a*u) (a*v) r := by
    unfold blend1184
    ring
  unfold expr1238
  simp only [h,mix1305,b,blendSum1184]

end Gap

open Finset
namespace Gap

def denominator1306 (n T W c d : ℕ) : ℤ :=
  mass1272 n T (100*W)*100^(c+d+1)

lemma denomEq1306 (n T W c d : ℕ) :
    (denominator1306 n T W c d:ℝ)=mass1272 n T (100*W)*(100:ℝ)^(c+d+1) := by
  simp [denominator1306]

lemma err1306 (n T W c d : ℕ) (ge : 10 ≤ n) (m : Fin 4) :
    (((denominator1306 n T W c d)/39916800:ℤ):ℝ)*143*norm1207 m =
      (denominator1306 n T W c d:ℝ)*err1227 m := by
  have a : (39916800:ℕ) ∣ mass1272 n T (100*W) :=
    (show 39916800=Nat.factorial 11 by decide) ▸
    (Nat.factorial_dvd_factorial (show 11 ≤ n+1 by omega)).trans (dvd_mul_right _ _)
  have b : (39916800:ℤ) ∣ denominator1306 n T W c d := dvd_mul_of_dvd_left (by exact_mod_cast a) _
  have g : (((denominator1306 n T W c d)/39916800:ℤ):ℝ)*39916800 =
      (denominator1306 n T W c d:ℝ) := by exact_mod_cast Int.ediv_mul_cancel b
  unfold err1227 fee1204
  linear_combination (norm1207 m:ℝ)*143/39916800*g

lemma tail1306 (n T W c d : ℕ) (q A : ℝ) :
    100^(c+d+1)*((T:ℝ)*W)^n*(4*q)^(n+1)*3*A =
    (denominator1306 n T W c d:ℝ)*rem1235 (n+1) (q/100) (3*(100*A)) := by
  rw [denomEq1306]
  unfold mass1272 rem1235
  push_cast
  have h : (0:ℝ)<(n+1).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [mul_pow,div_pow,pow_succ]
  field_simp

end Gap

open Finset
namespace Gap

noncomputable def bill1307 (c d P a b F G E J L H t w u v : ℝ) :=
  (a-b/100)*E + max 0 J*(H-L)^2/40000 +
  (c*tax1226 F G (P/100) 1+d*tax1226 F G (P/100) 0+
  t*(1-t*u)*(F+G*(t*u))+w*(0-w*v)*(F+G*(w*v)))

def scale1307 (T R : ℝ) := 1000000*T^2*R^3

set_option maxHeartbeats 1500000 in
lemma charge1307 (D T R err rem c d P a b F G E J L H t w u v : ℝ) :
    let Q := scale1307 T R
    let pay := (100*a-b)*E
    let A := -1-Q*(D*err)-Q*(D*rem)-
      D*T^2*R^3*(10000*pay+25*max 0 J*(H-L)^2+(100*c-(c+d)*P)*(100*F*P+G*P^2))
    cubic1274 (R*t) (R*w) A (-1000000*D*T^2*R^2*F)
      (-1000000*D*T*R*(G-F)*(T*u)+0)
      (1000000*D*T*R*F*(T*v)) (1000000*D*G*(T*u)^2) (1000000*D*G*(T*v)^2) =
    -1-Q*D*(err+rem+bill1307 c d P a b F G E J L H t w u v) := by
  dsimp only
  unfold cubic1274 bill1307 tax1226 scale1307
  ring

noncomputable def endpoint1307 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b t w u v : ℝ) :=
  expr1238 (n+1) t w (t*u) (w*v) (head1304 m P c d b a) +
  (err1227 m + rem1235 (n+1) ((100-L-(c+d:ℝ)*P)/100) (3*(100*(norm1207 m:ℝ))) +
    bill1307 c d P (if a then 1 else 0) b F G E J L H t w u v)

lemma truth1307 (a : Bool) : ((if a then 100 else 0:ℤ):ℝ)=100*(if a then 1 else 0:ℝ) := by
  cases a <;> norm_num

end Gap

open Finset
namespace Gap

def initial1308 (n T W : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b : ℤ) :=
  let R := 100*W
  let D := denominator1306 n T W c d
  let Q : ℤ := 1000000*(T:ℤ)^2*(R:ℤ)^3
  let q := left1302 P c d L
  let pay := ((if a then 100 else 0)-b)*E
  (-1 - Q*(D/39916800)*143*norm1207 m -
    Q*100^(c+d+1)*((T:ℤ)*W)^n*(4*q)^(n+1)*3*norm1207 m -
    D*(T:ℤ)^2*(R:ℤ)^3*(10000*pay+25*max 0 J*(H-L)^2+
      (100*c-(c+d:ℤ)*P)*(100*F*P+G*P^2)))

set_option maxHeartbeats 800000 in
lemma initialEq1308 (n T W : ℕ) (ge : 10 ≤ n) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b : ℤ) :
    let R : ℝ := 100*W
    let D : ℝ := denominator1306 n T W c d
    let Q := scale1307 T R
    let pay := (100*(if a then 1 else 0:ℝ)-b)*E
    let rem := rem1235 (n+1) ((100-L-(c+d:ℝ)*P)/100) (3*(100*(norm1207 m:ℝ)))
    (initial1308 n T W m P c d a L H F G E J b:ℝ) =
    -1-Q*(D*err1227 m)-Q*(D*rem)-
      D*T^2*R^3*(10000*pay+25*max 0 (J:ℝ)*(H-L:ℝ)^2+
      (100*c-(c+d:ℝ)*P)*(100*F*P+G*(P:ℝ)^2)) := by
  dsimp only
  unfold initial1308 scale1307 left1302
  dsimp only
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast,Int.cast_max,Int.cast_zero,Nat.cast_mul,Nat.cast_ofNat,truth1307]
  rw [← err1306 n T W c d ge m,← tail1306]
  ring

end Gap

open Finset
namespace Gap

noncomputable def fee1309 (n T W c d : ℕ) :=
  scale1307 T (100*W)*(denominator1306 n T W c d:ℝ)

set_option maxHeartbeats 800000 in
lemma chargeEq1309 (n T W : ℕ) (ge : 10 ≤ n) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E J b : ℤ) (t w u v : ℝ) :
    let R := 100*W
    let D := denominator1306 n T W c d
    let Q : ℤ := 1000000*(T:ℤ)^2*(R:ℤ)^3
    ((-Q:ℤ):ℝ)*(mass1272 n T R*100^(c+d+1)*
      expr1238 (n+1) t w (t*u) (w*v) (head1304 m P c d b a)) +
    charge1275 (R*t) (R*w) (T*u) (T*v) (initial1308 n T W m P c d a L H F G E J b)
      (-1000000*D*T^2*R^2*F) (-1000000*D*T*R*(G-F)) (1000000*D*T*R*F) (1000000*D*G) 0 =
    -1-fee1309 n T W c d*endpoint1307 n m P c d a L H F G E J b t w u v := by
  dsimp only
  unfold charge1275 fee1309 endpoint1307
  rw [← denomEq1306]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,
    Int.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  rw [initialEq1308 n T W ge]
  rw [charge1307]
  unfold scale1307
  ring

end Gap

open Finset
namespace Gap

def side1310 (n : ℕ) (l h i j : ℤ) :=
  n • (unit1263 2+unit1263 3) + (deg1285 0 n l h + deg1285 1 n i j)

set_option maxHeartbeats 800000 in
lemma eval1310 {n T W : ℕ} (ge : 10 ≤ n) (k : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ)
    (a : Bool) (L H l h i j r z F G E J b : ℤ)
    (p : Point1253) (t w u v : ℝ)
    (hu : blend1184 l h (p 0)=T*u) (hv : blend1184 i j (p 1)=T*v)
    (ht : blend1184 r z (p 2)*(t+w)=W*t)
    (hq : blend1184 (left1302 P c d L) (left1302 P c d H) (p 3)=100*(t+w)) :
    enc1254 k (strides1262 (degree1302 n l h i j)) p (side1310 n l h i j)
      (value1302 k n T W m P c d a L H l h i j r z F G E J b)
      (-1-fee1309 n T W c d*endpoint1307 n m P c d a L H F G E J b t w u v) := by
  let s := strides1262 (degree1302 n l h i j)
  let A := bank1285 k s p 0 n T l h (by omega) u hu
  let B := bank1285 k s p 1 n T i j (by omega) v hv
  have x := dir1263 k s p 3 (left1302 P c d L) (left1302 P c d H)
  unfold blend1184 at ht hq
  rw [hq] at x
  have hl := times1255 (dir1263 k s p 2 r z) x
  have hw := times1255 (dir1263 k s p 2 (W-r) (W-z)) x
  have hh := times1255 (dir1263 k s p 2 1 1) (dir1263 k s p 3 1 1)
  simp only [Int.cast_one,mul_one,sub_add_cancel] at hh
  push_cast at hw
  rw [show ((1-p 2)*r+p 2*z)*(100*(t+w))=(((100*W:ℕ):ℝ)*t) by
    push_cast;linear_combination 100*ht] at hl
  rw [show ((1-p 2)*(W-r:ℝ)+p 2*(W-z:ℝ))*(100*(t+w))=(((100*W:ℕ):ℝ)*w) by
    push_cast;linear_combination -100*ht] at hw
  rw [← chargeEq1309 n T W ge]
  exact totalEq1277 (by omega : 3 ≤ n) (boardEq1304 m P c d b a) A B hl hw hh _ _ _ _ _ _ _

end Gap

open Finset
namespace Gap

noncomputable def ends1311 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (L H F G E U V J b : ℤ) (t w u v : ℝ) :=
  endpoint1307 n m P c d a L H (F+U*b:ℤ) (G+V*b:ℤ) (E+J*b:ℤ) (100*J:ℤ) b t w u v

lemma neg1311 {k n : ℕ} {s d : Powers1253} {p : Point1253} {a b : Code1254} {x y C : ℝ}
    (fmt : format1253 s (unit1263 3+d) n) (hp : ∀ i,p i ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ C)
    (l : enc1254 k s p d a (-1-C*x)) (r : enc1254 k s p d b (-1-C*y))
    (ok : accept1276 k n (seg1263 k s 3 1 0*a + seg1263 k s 3 0 1*b)) :
    blend1184 x y (p 3) < 0 := by
  have t := valid1276 fmt hp (plus1254 (times1255 (dir1263 k s p 3 1 0) l)
    (times1255 (dir1263 k s p 3 0 1) r)) ok
  push_cast at t
  by_contra! h
  unfold blend1184 at h
  linarith only [t,mul_nonneg hc h]

lemma both1311 {n k T W : ℕ} (ge : 10 ≤ n) {m : Fin 4} {P : ℤ} {c d : ℕ}
    {a : Bool} {L H l h i j r z F G E U V J : ℤ}
    (ok : test1302 k n T W m P c d a L H l h i j r z F G E U V J)
    (p : Point1253) (hp : ∀ i,p i ∈ Set.Icc (0:ℝ) 1) (t w u v : ℝ)
    (hu : blend1184 l h (p 0)=T*u) (hv : blend1184 i j (p 1)=T*v)
    (ht : blend1184 r z (p 2)*(t+w)=W*t)
    (hq : blend1184 (left1302 P c d L) (left1302 P c d H) (p 3)=100*(t+w)) :
    blend1184 (ends1311 n m P c d a L H F G E U V J L t w u v)
      (ends1311 n m P c d a L H F G E U V J H t w u v) (p 3) < 0 := by
  have hc : 0 ≤ fee1309 n T W c d := by
    unfold fee1309 scale1307
    rw [denomEq1306]
    positivity
  have q (b : ℤ) := eval1310 ge k m P c d a L H l h i j r z (F+U*b) (G+V*b)
    (E+J*b) (100*J) b p t w u v hu hv ht hq
  exact neg1311 (format1262 _) hp hc (q L) (q H) ok

end Gap

open Finset
namespace Gap

lemma chord1312 (p L H J : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (max 0 (100*J)/40000-J/100*p*(1-p))*(H-L)^2 := by
  refine mul_nonneg ?_ (sq_nonneg _)
  have f : J*(p*(1-p)) ≤ max 0 (100*J)/100*(1/4) :=
    mul_le_mul (by linarith [le_max_right (0:ℝ) (100*J)])
      (by nlinarith [sq_nonneg (p-1/2)]) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (div_nonneg (le_max_left _ _) (by norm_num))
  linarith

noncomputable def actual1312 (c d P a b F G E J t w u v : ℝ) :=
  (a-b/100)*(E+J*b) + (c*tax1226 F G (P/100) 1+d*tax1226 F G (P/100) 0+
  t*(1-t*u)*(F+G*(t*u))+w*(0-w*v)*(F+G*(w*v)))

set_option maxHeartbeats 1500000 in
lemma bill1312 (p c d P a L H F G E U V J t w u v : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let b := blend1184 L H p
    actual1312 c d P a b (F+U*b) (G+V*b) E J t w u v ≤
    blend1184 (bill1307 c d P a L (F+U*L) (G+V*L) (E+J*L) (100*J) L H t w u v)
      (bill1307 c d P a H (F+U*H) (G+V*H) (E+J*H) (100*J) L H t w u v) p := by
  dsimp only
  unfold actual1312 bill1307 tax1226 blend1184
  linear_combination chord1312 p L H J hp

lemma remainder1312 (n : ℕ) (r w A : ℝ) (h : 0 ≤ r) (u : r ≤ w) (a : 0 ≤ A) :
    rem1235 n r A ≤ rem1235 n w A := by
  unfold rem1235
  gcongr

end Gap

open Finset
namespace Gap

noncomputable def target1313 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (F G E U V J : ℤ) (b t w u v : ℝ) :=
  expr1238 (n+1) t w (t*u) (w*v) (head1304 m P c d b a) +
    rem1235 (n+1) (t+w) (3*(100*(norm1207 m:ℝ))) + err1227 m +
    actual1312 c d P (if a then 1 else 0) b (F+U*b) (G+V*b) E J t w u v

set_option maxHeartbeats 1000000 in
lemma below1313 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool) (L H F G E U V J : ℤ)
    (p t w u v : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (pos : 0 ≤ t+w)
    (high : t+w ≤ (100-L-(c+d:ℝ)*P)/100) :
    target1313 n m P c d a F G E U V J (blend1184 L H p) t w u v ≤
    blend1184 (ends1311 n m P c d a L H F G E U V J L t w u v)
      (ends1311 n m P c d a L H F G E U V J H t w u v) p := by
  have b := bill1312 p c d P (if a then 1 else 0) L H F G E U V J t w u v hp
  dsimp only at b
  have hn := (bounds1207 m).1
  have r := remainder1312 (n+1) _ _ (3*(100*(norm1207 m:ℝ))) pos high (by positivity)
  unfold target1313 ends1311 endpoint1307
  rw [headEq1305,exprEq1305]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  unfold blend1184 at b ⊢
  linarith only [b,r]

end Gap

open Finset
namespace Gap

lemma local1314 {n k T W : ℕ} (ge : 10 ≤ n) {m : Fin 4} {P : ℤ} {c d : ℕ}
    {a : Bool} {L H l h i j r z F G E U V J : ℤ}
    (ok : test1302 k n T W m P c d a L H l h i j r z F G E U V J)
    {b t w u v q : ℝ} (hb : b ∈ Set.Icc (L:ℝ) H)
    (hu : T*u ∈ Set.Icc (l:ℝ) h) (hv : T*v ∈ Set.Icc (i:ℝ) j)
    (ht : W*q ∈ Set.Icc (r:ℝ) z) (eq : q*(t+w)=t)
    (pos : 0 ≤ t+w) (sum : 100*(t+w)=100-b-(c+d:ℝ)*P) :
    target1313 n m P c d a F G E U V J b t w u v < 0 := by
  obtain ⟨x,mx,ex⟩ := part1279 hu
  obtain ⟨y,my,ey⟩ := part1279 hv
  obtain ⟨g,mg,eg⟩ := part1279 ht
  obtain ⟨s,ms,es⟩ := part1279 hb
  let p : Point1253 := ![x,y,g,s]
  have hp (i) : p i ∈ Set.Icc (0:ℝ) 1 := by
    fin_cases i
    · exact mx
    · exact my
    · exact mg
    · exact ms
  have high : t+w ≤ (100-L-(c+d:ℝ)*P)/100 := by linarith [hb.1]
  have hq : blend1184 (left1302 P c d L) (left1302 P c d H) (p 3) = 100*(t+w) := by
    change blend1184 _ _ s = _
    unfold left1302 blend1184
    push_cast
    linarith
  have th : blend1184 r z (p 2)*(t+w)=W*t := by
    change ((1-g)*r+g*z)*(t+w)=_
    rw [eg,mul_assoc,eq]
  have hh := both1311 ge ok p hp t w u v ex ey th hq
  rw [← es]
  exact (below1313 n m P c d a L H F G E U V J s t w u v ms pos high).trans_lt hh

end Gap

open Finset
namespace Gap

lemma share1315 {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    ∃ q ∈ Set.Icc (0:ℝ) 1,q*(t+w)=t := by
  by_cases h : t+w=0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have p : 0 < t+w := lt_of_le_of_ne (by linarith) (Ne.symm h)
  exact ⟨t/(t+w), ⟨div_nonneg ht p.le,(div_le_one p).mpr (by linarith)⟩, div_mul_cancel₀ _ h⟩

end Gap

open Finset
namespace Gap

def low1316 (i : ℕ) : ℤ := if i=0 then 0 else 6/(i:ℤ)
def hi1316 (T i : ℕ) : ℤ := if i=0 then 6/(T:ℤ) else 6/(i:ℤ)

def unit1316 (P H : ℤ) (c d i j : ℕ) : ℕ :=
  if i=0 ∧ j=0 then 1 else max 1 (left1302 P c d H).toNat

def lower1316 (W : ℕ) (P : ℤ) (j : ℕ) : ℤ :=
  if j=0 then 0 else max 0 (W-P*j)
def upper1316 (W : ℕ) (P : ℤ) (i : ℕ) : ℤ :=
  if i=0 then W else min (W:ℤ) (P*i)

def checks1316 (n T : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a split : Bool)
    (L H F G E U V J : ℤ) :=
  ∀ i j : Fin T,
    let W := unit1316 P H c d i j
    let l := lower1316 W P j
    let h := upper1316 W P i
    let k := if i.val=0 ∧ j.val=0 then 419 else 599
    let test := fun u r w => test1302 k n 6 u m P c d a L H
      (low1316 i) (hi1316 T i) (low1316 j) (hi1316 T j) r w F G E U V J
    l ≤ h → if split then test (2*W) (2*l) (l+h) ∧ test (2*W) (l+h) (2*h) else test W l h

def mid1316 (c d : ℕ) (a : Bool) (L H : ℤ) :=
  checks1316 (if c+d=0 then 17 else if c+d=1 then 13 else 10) 3 2 30 c d a false L H
    (-11434469000) 26474613000 2704583000 61479030 (-845400220) (-183344870)

def high1316 (c d : ℕ) (a : Bool) (L H : ℤ) :=
  checks1316 (if c+d=0 then 16 else 10) 2 3 50 c d a (decide (c+d=0) && !a) L H
    (-4808662000) 2888234000 (-1290405000) (-50848340) 263811620 13904050
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_0_0_20 : mid1316 0 0 false 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap

lemma choose1318 {T : ℕ} (ht : T=2 ∨ T=3) {P : ℤ} {t x : ℝ} (a : axis1239 (P/100) t x) :
    0 ≤ t ∧ ∃ u : ℝ, x=t*u ∧ ∃ i : Fin T, (i.val ≠ 0 → 100*t ≤ P*i.val) ∧
      6*u ∈ Set.Icc (low1316 i:ℝ) (hi1316 T i) := by
  obtain ⟨u,e,h,v⟩ := axis1265 a T (by omega)
  refine ⟨h,u,e,?_⟩
  rcases v with v|⟨i,hi,lt,g⟩
  · obtain ⟨l,r⟩ := v
    refine ⟨⟨0,by omega⟩,by simp,?_⟩
    rcases ht with rfl|rfl <;> norm_num [Set.mem_Icc,low1316,hi1316] at r ⊢ <;>
      constructor <;> linarith
  have b := a.1.2
  rw [e,g] at b
  refine ⟨⟨i,lt⟩,?_,?_⟩
  · intro _
    have c : i=1 ∨ i=2 := by omega
    rcases c with rfl|rfl <;> norm_num at b ⊢ <;> linarith
  · have c : i=1 ∨ i=2 := by omega
    rcases c with rfl|rfl <;> norm_num [Set.mem_Icc,low1316,hi1316,g]

end Gap

open Finset
namespace Gap

lemma angle1319 {P H : ℤ} {c d i j : ℕ} {t w b q : ℝ} (p : 1 ≤ P)
    (hi : i ≠ 0 → 100*t ≤ P*i) (hj : j ≠ 0 → 100*w ≤ P*j)
    (hb : b ≤ H) (sum : 100*(t+w)=100-b-(c+d:ℝ)*P)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (eq : q*(t+w)=t) :
    let W := unit1316 P H c d i j
    W*q ∈ Set.Icc (lower1316 W P j:ℝ) (upper1316 W P i) := by
  let W := unit1316 P H c d i j
  have bound : W=1 ∨ (W:ℝ) ≤ 100*(t+w) := by
    unfold W unit1316
    split
    · exact .inl rfl
    by_cases h : left1302 P c d H ≤ 1
    · left;omega
    right
    rw [max_eq_right (by omega : 1 ≤ (left1302 P c d H).toNat),sum]
    have z : ((left1302 P c d H).toNat:ℝ)=(left1302 P c d H:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ left1302 P c d H)
    rw [z]
    unfold left1302
    push_cast
    linarith
  have cut (x r : ℝ) (n : ℕ) (nz : n ≠ 0) (hn : 100*x ≤ P*n)
      (lo : 0 ≤ r) (up : r ≤ 1) (er : r*(t+w)=x) : W*r ≤ P*n := by
    rcases bound with h|h
    · rw [h,Nat.cast_one,one_mul]
      exact up.trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast p)
        (by exact_mod_cast (show 1 ≤ n by omega)))
    exact (mul_le_mul_of_nonneg_right h lo).trans (by linarith)
  have hz : (0:ℝ) ≤ W*q := mul_nonneg (by positivity) hq.1
  have hw : (W:ℝ)*q ≤ W := mul_le_of_le_one_right (by positivity) hq.2
  change W*q ∈ Set.Icc (lower1316 W P j:ℝ) (upper1316 W P i)
  constructor
  · unfold lower1316
    split
    · simpa only [Int.cast_zero]
    next z =>
      have u := cut w (1-q) j z (hj z) (sub_nonneg.mpr hq.2) (by linarith [hq.1]) (by linarith)
      push_cast
      exact max_le hz (by linarith)
  · unfold upper1316
    split
    · simpa only [Int.cast_natCast]
    next z =>
      push_cast
      exact le_min hw (cut t q i z (hi z) hq.1 hq.2 eq)

end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_0_0_25 : mid1316 0 0 false 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_0_1_20 : mid1316 0 0 true 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_0_1_25 : mid1316 0 0 true 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_1_0_20 : mid1316 0 1 false 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_1_0_25 : mid1316 0 1 false 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_1_1_20 : mid1316 0 1 true 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_1_1_25 : mid1316 0 1 true 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_0_0_20 : mid1316 1 0 false 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_0_0_25 : mid1316 1 0 false 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_0_1_20 : mid1316 1 0 true 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_0_1_25 : mid1316 1 0 true 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_2_0_20 : mid1316 0 2 false 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_2_0_25 : mid1316 0 2 false 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_2_1_20 : mid1316 0 2 true 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_0_2_1_25 : mid1316 0 2 true 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_1_0_20 : mid1316 1 1 false 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_1_0_25 : mid1316 1 1 false 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_1_1_20 : mid1316 1 1 true 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_1_1_1_25 : mid1316 1 1 true 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_2_0_0_20 : mid1316 2 0 false 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_2_0_0_25 : mid1316 2 0 false 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_2_0_1_20 : mid1316 2 0 true 20 25 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok2_2_0_1_25 : mid1316 2 0 true 25 30 := by
  unfold mid1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_0_0_30 : high1316 0 0 false 30 40 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_0_0_40 : high1316 0 0 false 40 50 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_0_0_50 : high1316 0 0 false 50 52 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_0_1_30 : high1316 0 0 true 30 40 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_0_1_40 : high1316 0 0 true 40 50 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_0_1_50 : high1316 0 0 true 50 52 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_1_0_30 : high1316 0 1 false 30 40 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_1_0_40 : high1316 0 1 false 40 50 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_1_1_30 : high1316 0 1 true 30 40 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_0_1_1_40 : high1316 0 1 true 40 50 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_1_0_0_30 : high1316 1 0 false 30 40 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_1_0_0_40 : high1316 1 0 false 40 50 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_1_0_1_30 : high1316 1 0 true 30 40 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem ok3_1_0_1_40 : high1316 1 0 true 40 50 := by
  unfold high1316 checks1316 test1302 accept1276 pass1251
  decide +kernel
end Gap

open Finset
namespace Gap

def zone1326 (n : ℕ) (m : Fin 4) (P : ℤ) (c d : ℕ) (a : Bool)
    (F G E U V J : ℤ) (b : ℝ) :=
  ∀ t w x y : ℝ, axis1239 (P/100) t x → axis1239 (P/100) w y →
    100*(t+w)=100-b-(c+d:ℝ)*P →
    expr1238 (n+1) t w x y (head1304 m P c d b a) +
    rem1235 (n+1) (t+w) (3*(100*(norm1207 m:ℝ))) +
    (err1227 m+(if a then 1-b/100 else 0-b/100)*(E+J*b)) +
    (c*tax1226 (F+U*b) (G+V*b) (P/100) 1+d*tax1226 (F+U*b) (G+V*b) (P/100) 0+
      t*(1-x)*(F+U*b+(G+V*b)*x)+w*(0-y)*(F+U*b+(G+V*b)*y)) < 0

lemma zoneEq1326 {n T : ℕ} (ge : 10 ≤ n) (ht : T=2 ∨ T=3)
    {m : Fin 4} {P : ℤ} (pos : 1 ≤ P) {c d : ℕ} {a split : Bool}
    {L H F G E U V J : ℤ} (ok : checks1316 n T m P c d a split L H F G E U V J)
    {b : ℝ} (hb : b ∈ Set.Icc (L:ℝ) H) : zone1326 n m P c d a F G E U V J b := by
  intro t w x y ax ay sum
  obtain ⟨pt,u,rfl,i,lt,hu⟩ := choose1318 ht ax
  obtain ⟨pw,v,rfl,j,lw,hv⟩ := choose1318 ht ay
  obtain ⟨q,hq,eq⟩ := share1315 pt pw
  let W := unit1316 P H c d i j
  let l := lower1316 W P j
  let h := upper1316 W P i
  have ang : W*q ∈ Set.Icc (l:ℝ) h := angle1319 pos lt lw hb.2 sum hq eq
  have z := ok i j (by exact_mod_cast ang.1.trans ang.2)
  have g : target1313 n m P c d a F G E U V J b t w u v < 0 := by
    split at z
    · rcases le_total (2*W*q) (l+h:ℝ) with h1|h1
      · refine local1314 ge z.1 hb (by simpa) (by simpa) ?_ eq (by linarith) sum
        push_cast
        exact ⟨by linarith [ang.1],h1⟩
      · refine local1314 ge z.2 hb (by simpa) (by simpa) ?_ eq (by linarith) sum
        push_cast
        exact ⟨h1,by linarith [ang.2]⟩
    · exact local1314 ge z hb (by simpa) (by simpa) ang eq (by linarith) sum
  unfold target1313 actual1312 at g
  rw [← ite_sub]
  linarith only [g]

end Gap

open Finset
namespace Gap

lemma translate1327 {n : ℕ} {m : Fin 4} {P : ℤ} {c d : ℕ} {a : Bool}
    {F G E U V J : ℤ} {b : ℝ} (h : zone1326 n m P c d a F G E U V J (100*b)) :
    major1240 (P/100) (1-b) (act1181 b (if a then 1 else 0) (mat1227 m))
    (err1227 m+((if a then 1 else 0)-b)*(E+(100*J:ℝ)*b))
    (F+(100*U:ℝ)*b) (G+(100*V:ℝ)*b) 0 0 (3*(100*(norm1207 m:ℝ))) c d (n+1) := by
  intro t w x y ax ay sum
  have g := h t w x y ax ay (by linarith)
  unfold head1304 at g
  rw [show (100:ℝ)*b/100=b by ring,← ite_sub,
    show (U:ℝ)*(100*b)=100*U*b by ring,show (V:ℝ)*(100*b)=100*V*b by ring,
    show (J:ℝ)*(100*b)=100*J*b by ring] at g
  simpa only [zero_mul,add_zero,sub_zero] using g

lemma finish1327 {n : ℕ} {m : Fin 4} {P : ℤ} {lo hi : ℝ} {F G E U V J : ℤ}
    (law : ∀ b : ℝ, b ∈ Set.Icc (100*lo) (100*hi) → ∀ a : Bool, ∀ c d : ℕ,
      c+d ≤ n → (c+d:ℝ)*P ≤ 100-b → ∃ k, zone1326 k m P c d a F G E U V J b) :
    topCheck1242 (P/100) lo hi n m F G E (100*U) (100*V) (100*J) := by
  intro b hb a bit c d le cap
  have h := law (100*b) ⟨by linarith [hb.1],by linarith [hb.2]⟩
  rcases bit with rfl|rfl
  · obtain ⟨k,t⟩ := h false c d le (by linarith)
    refine ⟨k+1,?_⟩
    have y := translate1327 (b:=b) t
    simpa only [Bool.false_eq_true,↓reduceIte] using y
  · obtain ⟨k,t⟩ := h true c d le (by linarith)
    refine ⟨k+1,?_⟩
    have y := translate1327 (b:=b) t
    simpa only [Bool.false_eq_true,↓reduceIte] using y

end Gap

open Finset
namespace Gap

def middle1328 :=
  ∀ c d : ℕ,c+d ≤ 2 → ∀ a : Bool, mid1316 c d a 20 25 ∧ mid1316 c d a 25 30

lemma mid1328 {c d : ℕ} {a : Bool} {L H : ℤ} (h : mid1316 c d a L H) {b : ℝ}
    (hb : b ∈ Set.Icc (L:ℝ) H) :
    ∃ k, zone1326 k 2 30 c d a (-11434469000) 26474613000 2704583000 61479030
      (-845400220) (-183344870) b := by
  unfold mid1316 at h
  refine ⟨_,zoneEq1326 ?_ (.inr rfl) (by decide) h hb⟩
  split_ifs <;> decide

lemma middleOk1328 (s : middle1328) :
    peak1229 (3/10) (1/5) (3/10) 2 (-11434469000) 26474613000 2704583000
      6147903000 (-84540022000) (-18334487000) := by
  have law : topCheck1242 (3/10) (1/5) (3/10) 2 2 (-11434469000) 26474613000 2704583000
      6147903000 (-84540022000) (-18334487000) := by
    have q := @finish1327 2 2 30 (1/5) (3/10) (-11434469000) 26474613000 2704583000
      61479030 (-845400220) (-183344870)
    norm_num only at q
    apply q
    intro b hb a c d le _
    obtain ⟨x,y⟩ := hb
    rcases le_total b 25 with l|l
    · exact mid1328 (s c d le a).1 (by norm_num [Set.mem_Icc];constructor <;> linarith)
    exact mid1328 (s c d le a).2 (by norm_num [Set.mem_Icc];constructor <;> linarith)
  apply topCheck1242_ok law <;> norm_num [Set.mem_Icc]

end Gap

open Finset
namespace Gap

def upper1329 :=
  ∀ c d : ℕ,c+d ≤ 1 → ∀ a : Bool, high1316 c d a 30 40 ∧ high1316 c d a 40 50 ∧
    (c+d=0 → high1316 c d a 50 52)

lemma high1329 {c d : ℕ} {a : Bool} {L H : ℤ} (h : high1316 c d a L H) {b : ℝ}
    (hb : b ∈ Set.Icc (L:ℝ) H) :
    ∃ k, zone1326 k 3 50 c d a (-4808662000) 2888234000 (-1290405000) (-50848340) 263811620 13904050 b := by
  unfold high1316 at h
  refine ⟨_,zoneEq1326 ?_ (.inl rfl) (by decide) h hb⟩
  split_ifs <;> decide

lemma upperOk1329 (s : upper1329) :
    peak1229 (1/2) (3/10) (103/200) 3 (-4808662000) 2888234000 (-1290405000)
      (-5084834000) 26381162000 1390405000 := by
  have law : topCheck1242 (1/2) (3/10) (103/200) 1 3 (-4808662000) 2888234000 (-1290405000)
      (-5084834000) 26381162000 1390405000 := by
    have q := @finish1327 1 3 50 (3/10) (103/200) (-4808662000) 2888234000 (-1290405000)
      (-50848340) 263811620 13904050
    norm_num only at q
    apply q
    intro b hb a c d le cap
    obtain ⟨x,y⟩ := hb
    rcases le_total b 40 with l|l
    · exact high1329 (s c d le a).1 (by norm_num [Set.mem_Icc];constructor <;> linarith)
    by_cases h : b ≤ 50
    · exact high1329 (s c d le a).2.1 (by norm_num [Set.mem_Icc];constructor <;> linarith)
    have hz : c+d=0 := by
      by_contra hn
      have z : (1:ℝ) ≤ (c+d:ℝ) := by exact_mod_cast (show 1 ≤ c+d by omega)
      linarith
    exact high1329 ((s c d le a).2.2 hz) (by norm_num [Set.mem_Icc];constructor <;> linarith)
  apply topCheck1242_ok law <;> norm_num [Set.mem_Icc]

end Gap

namespace Gap
theorem checked2 : middle1328 := by
  intro c d h a
  have hc : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc with rfl|rfl|rfl
  · have hd : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases hd with rfl|rfl|rfl
    · cases a
      · exact ⟨ok2_0_0_0_20,ok2_0_0_0_25⟩
      · exact ⟨ok2_0_0_1_20,ok2_0_0_1_25⟩
    · cases a
      · exact ⟨ok2_0_1_0_20,ok2_0_1_0_25⟩
      · exact ⟨ok2_0_1_1_20,ok2_0_1_1_25⟩
    · cases a
      · exact ⟨ok2_0_2_0_20,ok2_0_2_0_25⟩
      · exact ⟨ok2_0_2_1_20,ok2_0_2_1_25⟩
  · have hd : d=0 ∨ d=1 := by omega
    rcases hd with rfl|rfl
    · cases a
      · exact ⟨ok2_1_0_0_20,ok2_1_0_0_25⟩
      · exact ⟨ok2_1_0_1_20,ok2_1_0_1_25⟩
    · cases a
      · exact ⟨ok2_1_1_0_20,ok2_1_1_0_25⟩
      · exact ⟨ok2_1_1_1_20,ok2_1_1_1_25⟩
  · have hd : d=0 := by omega
    rcases hd with rfl
    · cases a
      · exact ⟨ok2_2_0_0_20,ok2_2_0_0_25⟩
      · exact ⟨ok2_2_0_1_20,ok2_2_0_1_25⟩

end Gap

namespace Gap
theorem checked3 : upper1329 := by
  intro c d h a
  have hc : c=0 ∨ c=1 := by omega
  rcases hc with rfl|rfl
  · have hd : d=0 ∨ d=1 := by omega
    rcases hd with rfl|rfl
    · cases a
      · exact ⟨ok3_0_0_0_30,ok3_0_0_0_40,fun _ => ok3_0_0_0_50⟩
      · exact ⟨ok3_0_0_1_30,ok3_0_0_1_40,fun _ => ok3_0_0_1_50⟩
    · cases a
      · exact ⟨ok3_0_1_0_30,ok3_0_1_0_40,fun hn => by omega⟩
      · exact ⟨ok3_0_1_1_30,ok3_0_1_1_40,fun hn => by omega⟩
  · have hd : d=0 := by omega
    rcases hd with rfl
    · cases a
      · exact ⟨ok3_1_0_0_30,ok3_1_0_0_40,fun hn => by omega⟩
      · exact ⟨ok3_1_0_1_30,ok3_1_0_1_40,fun hn => by omega⟩

end Gap

open OMA.S_mo_271115 Gap Finset
theorem OMA.solution : OMA.R_mo_271115_R2.H1 := by
  intro n _ _ inst S sz
  have limits : bands1229 := ⟨middleOk1328 checked2,upperOk1329 checked3⟩
  have vert : vertical955 n := finish1178 (close1211 (light1227_ok light1299)
    (bands1229_ok limits).1 (bands1229_ok limits).2 n)
  let A := univ.filter fun j => 0 < (supportAt S j).card
  let V := fun i : A => supportAt S i.val
  have occ : ∀ i, 0 < (V i).card := fun i => (mem_filter.mp i.property).2
  have total : ∑ i, (V i).card = n := by
    rw [← sum_subtype A (fun j => Iff.rfl) (fun j => (supportAt S j).card)]
    unfold A
    rw [sum_filter_of_ne (by intro j _ h;exact Nat.pos_of_ne_zero h),support_sum,sz]
  obtain ⟨u,ok⟩ : ∃ u : A → Fin n, budget953 (fun x => ∑ i, if x+u i ∈ V i then 1 else 0) := by
    rcases selectors954 V occ total with h|h|⟨u,hu⟩
    · exact vert _ V occ total (.inl h)
    · exact vert _ V occ total (.inr h)
    · exact ⟨u,beta953 _ hu⟩
  let v : Shifts n := fun i => if h : i ∈ A then u ⟨i,h⟩ else 0
  let a : Shifts n := fun j => -v j
  let R := rowView S a
  have size : (fun x => (R x).card) = (fun x => ∑ i, if x+u i ∈ V i then 1 else 0) := by
    funext x
    unfold R a
    rw [loads955]
    let f := fun j => if x+v j ∈ supportAt S j then 1 else 0
    have mem : ∀ j ∈ univ, f j ≠ 0 → 0 < (supportAt S j).card := by
      intro j _ h
      by_cases hj : x+v j ∈ supportAt S j
      · exact card_pos.mpr ⟨_,hj⟩
      · simp [f,hj] at h
    rw [← sum_filter_of_ne mem, sum_subtype A (fun j => Iff.rfl) f]
    exact sum_congr rfl fun i _ => by simp [V,f,v,i.property]
  rw [← size] at ok
  have all : ∑ x, (R x).card = n := by
    rw [show R = supportAt (S.image (across a)) from rfl, support_sum,
      card_image_of_injective _ (across_inj a),sz]
  exact ⟨a,all,ok⟩
