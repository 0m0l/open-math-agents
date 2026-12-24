import OMAReductions.R_mo_444983_R2
import Mathlib

/-!
# Two exceptional runs in the Young boundary
Credit: @qtyan0721. The consecutive-window method was suggested by the
December 12 desk notes of @mariebks. See the author's notes 2538611
and 2538615 on the parent for the mathematical derivation of the layer law.

For runs 1^a x 1^b y 1^c we recover both mark lengths and all positions.
The argument uses neither a bound on lengths nor character moments.
The analytic identity linking the census to the layers is left as H2.
-/

namespace OMA.R_mo_444983_R2_H2_R1
open Finset OMA.S_mo_444983
/-- A six-step initialization. The two marked runs are sorted by reversal.
Coordinates 2,3,4 count ordinary runs before, between, after the marks. -/
def H1 : Prop :=
  let W (p : ℕ → ℕ) :=
    List.replicate (p 2) 1 ++ [p 0] ++ List.replicate (p 3) 1 ++ [p 1] ++ List.replicate (p 4) 1
  let R (p : ℕ → ℕ) :=
    let l := (W p).zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun q => q.1 == 0)).map fun q => (l.drop q.2).count 1
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  let Q (p : ℕ → ℕ) (s : ℕ) :=
    (I s (p 2+2)+I s (p 3+2)+I s (p 4+2),
     I s (p 0)+(if p 0=p 1 then I s (p 0+p 3+1) else I s (p 0+p 4+1)),
     I s (p 1)+(if p 0=p 1 then 0 else I s (p 1+p 2+1)))
  let valid (D : YoungDiagram) (p : ℕ → ℕ) :=
    2 ≤ p 0 ∧ p 0 ≤ p 1 ∧ (p 0=p 1 → p 2 ≤ p 4) ∧
    2*ext D 1=p 2+p 3+p 4+4 ∧ (R p = D.rowLens ∨ R p = D.transpose.rowLens)
  ∀ D E, ext D 2=(ext D 1-1)*ext D 1+4 → (∀ k ≤ 6, ext D k=ext E k) →
    ∃ p q, valid D p ∧ valid E q ∧ min (p 0) 3=min (q 0) 3 ∧ min (p 1) 3=min (q 1) 3 ∧
      ∀ k < 3, Q p k = Q q k

/-- The connected-window identity at one order. This is a local statement:
it uses the census only up to s+1. f z k i counts permutations with first
ascending run z then alternating comparisons, by oriented final rank. -/
def H2 : Prop :=
  let W (p : ℕ → ℕ) :=
    List.replicate (p 2) 1 ++ [p 0] ++ List.replicate (p 3) 1 ++ [p 1] ++ List.replicate (p 4) 1
  let R (p : ℕ → ℕ) :=
    let l := (W p).zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun q => q.1 == 0)).map fun q => (l.drop q.2).count 1
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  let Q (p : ℕ → ℕ) (s : ℕ) :=
    (I s (p 2+2)+I s (p 3+2)+I s (p 4+2),
     I s (p 0)+(if p 0=p 1 then I s (p 0+p 3+1) else I s (p 0+p 4+1)),
     I s (p 1)+(if p 0=p 1 then 0 else I s (p 1+p 2+1)))
  ∀ f : ℕ → ℕ → ℕ → ℤ,
    (∀ z i, f z z i=I i z) →
    (∀ z k i, z ≤ k → f z (k+1) i=∑ j ∈ range (k+1), if k < i+j then f z k j else 0) →
    ∀ (D E : YoungDiagram) (p q : ℕ → ℕ) (s : ℕ),
      (R p=D.rowLens ∨ R p=D.transpose.rowLens) → (R q=E.rowLens ∨ R q=E.transpose.rowLens) → Even (W p).length → (W p).length=(W q).length →
      2 ≤ p 0 → p 0 ≤ p 1 → 2 ≤ q 0 → q 0 ≤ q 1 →
      3 ≤ s → (∀ k ≤ s+1, ext D k=ext E k) →
      min (p 0) s=min (q 0) s → min (p 1) s=min (q 1) s →
      (∀ k < s, Q p k=Q q k) →
      let B (z : ℕ) := ∑ i ∈ range (s+1), f z s i
      let x := min (p 0) s
      let y := min (p 1) s
      let u := (-1:ℤ)^(x+1) * (if x=y ∧ x<s then -1 else 1)
      let v := (-1:ℤ)^(y+1)
      B 1*((Q p s).1-(Q q s).1)+
        B x*(u*((Q p s).2.1-(Q q s).2.1))+B y*(v*((Q p s).2.2-(Q q s).2.2))=0

/-- The remaining comparisons, excluding exactly two exceptional runs. -/
def H3 : Prop :=
  ∀ D E : YoungDiagram,
    ((∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ D ↔ i < r ∧ j < w) ↔
     (∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ E ↔ i < r ∧ j < w)) →
    ext D 2 ≠ (ext D 1-1)*ext D 1+4 →
    (∀ k, ext D k=ext E k) → E=D ∨ E=D.transpose

section
variable (f : ℕ → ℕ → ℕ → ℤ)
  (init : ∀ z i, f z z i=if i=z then 1 else 0)
  (step : ∀ z k i, z ≤ k → f z (k+1) i=∑ j ∈ range (k+1), if k < i+j then f z k j else 0)

include step in
lemma rank_order (z x y k : ℕ) (hz : z ≤ k) (hx : x ≤ k) (hy : y ≤ k)
    (base : ∀ i ≤ k, f x k i+f y k i ≤ f z k i)
    (strict : ∃ i ≤ k, f x k i+f y k i < f z k i) :
    ∀ s ≥ k, (∑ i ∈ range (s+1), f x s i)+(∑ i ∈ range (s+1), f y s i) <
      ∑ i ∈ range (s+1), f z s i := by
  intro s hs
  have aux : (∀ i ≤ s, f x s i+f y s i ≤ f z s i) ∧
      (∃ i ≤ s, f x s i+f y s i < f z s i) := by
    induction s, hs using Nat.le_induction with
    | base => exact ⟨base,strict⟩
    | succ s hs ih =>
      constructor
      · intro i _
        rw [step _ _ _ (hx.trans hs), step _ _ _ (hy.trans hs), step _ _ _ (hz.trans hs),
          ← sum_add_distrib]
        apply sum_le_sum
        intro j hj
        split
        · exact ih.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
        · simp
      · refine ⟨s+1, le_rfl, ?_⟩
        rw [step _ _ _ (hx.trans hs), step _ _ _ (hy.trans hs), step _ _ _ (hz.trans hs),
          ← sum_add_distrib]
        simp only [show ∀ j, s<s+1+j from fun j => by omega, if_true]
        apply sum_lt_sum
        · exact fun j hj => ih.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
        · obtain ⟨j,hj,h⟩ := ih.2
          exact ⟨j,mem_range.mpr (by omega),h⟩
  rw [← sum_add_distrib]
  apply sum_lt_sum
  · exact fun j hj => aux.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
  · obtain ⟨j,hj,h⟩ := aux.2
    exact ⟨j,mem_range.mpr (by omega),h⟩

include init step in
lemma rank_bounds (s : ℕ) (hs : 3 ≤ s) :
    let B (z : ℕ) := ∑ i ∈ range (s+1), f z s i
    B 2+B 3 < B 1 ∧ B s = 1 ∧ ∀ x y, 1 ≤ x → x < y → y ≤ s → B y < B x := by
  intro B
  refine ⟨?_,?_,?_⟩
  · have one : ∀ i, f 1 2 i=if i=0 then 0 else 1 := by
      intro i
      rw [step 1 1 i le_rfl]
      simp [init, sum_range_succ]
      split_ifs <;> omega
    have two : ∀ i, f 2 3 i=if i=0 then 0 else 1 := by
      intro i
      rw [step 2 2 i le_rfl]
      simp [init, sum_range_succ]
      split_ifs <;> omega
    have three (i : ℕ) : f 1 3 i=(if 2 < i+1 then 1 else 0)+(if 2 < i+2 then 1 else 0) := by
      rw [step 1 2 i (by decide)]
      simp [one, sum_range_succ]
    apply rank_order f step 1 2 3 3 (by decide) (by decide) le_rfl _ _ s hs
    · intro i hi
      rw [two,init,three]
      split_ifs <;> omega
    · exact ⟨2,by decide, by rw [two,init,three]; decide⟩
  · simp [B,init]
  · intro x y hx hxy hy
    have next (z : ℕ) (h : 1 ≤ z) (h' : z+1 ≤ s) : B (z+1) < B z := by
      have base (i : ℕ) : f z (z+1) i=if i=0 then 0 else 1 := by
        rw [step z z i le_rfl]
        simp only [init]
        rw [sum_eq_single z]
        · split_ifs <;> omega
        · intro j _ hj
          simp [hj]
        · simp
      have aux : (∀ i ≤ s, f (z+1) s i ≤ f z s i) ∧
          (∃ i ≤ s, f (z+1) s i < f z s i) := by
        clear B hy hs
        induction s, h' using Nat.le_induction with
        | base =>
          constructor
          · intro i hi
            rw [base,init]
            split_ifs <;> omega
          · exact ⟨1, by omega, by rw [base,init];simp [show z ≠ 0 by omega]⟩
        | succ s hs ih =>
          constructor
          · intro i _
            rw [step _ _ _ hs, step _ _ _ (by omega)]
            apply sum_le_sum
            intro j hj
            split
            · exact ih.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
            · exact le_rfl
          · refine ⟨s+1, le_rfl, ?_⟩
            rw [step _ _ _ hs, step _ _ _ (by omega)]
            simp only [show ∀ j, s<s+1+j from fun j => by omega, if_true]
            apply sum_lt_sum
            · exact fun j hj => ih.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
            · obtain ⟨j,hj,hlt⟩ := ih.2
              exact ⟨j,mem_range.mpr (by omega),hlt⟩
      apply sum_lt_sum
      · exact fun j hj => aux.1 j (Nat.le_of_lt_succ (mem_range.mp hj))
      · obtain ⟨j,hj,hlt⟩ := aux.2
        exact ⟨j,mem_range.mpr (by omega),hlt⟩
    induction y, hxy using Nat.le_induction with
    | base => exact next x hx hy
    | succ y h ih => exact lt_trans (next y (by omega) hy) (ih (by omega))
end

lemma unpack (B : ℕ → ℤ) (s x y : ℕ) (hs : 3 ≤ s) (hx : 2 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ s)
    (lead : B 2+B 3 < B 1) (tail : B s = 1)
    (lt : ∀ i j, 1 ≤ i → i < j → j ≤ s → B j < B i)
    (a b c : ℤ) (bb : -1 ≤ b ∧ b ≤ 1) (cc : -1 ≤ c ∧ c ≤ 1)
    (inner : x=y → y<s → c=0)
    (noncancel : x=y → b+c=0 → b=0)
    (eq : B 1*a+B x*b+B y*c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have pos (i : ℕ) (hi : 1 ≤ i) (h : i ≤ s) : 0 < B i := by
    rcases h.eq_or_lt with rfl|h
    · omega
    · have := lt i s hi h le_rfl
      omega
  have bx := pos x (by omega) (by omega)
  have by' := pos y (by omega) hy
  have b3 := pos 3 (by omega) hs
  have b2 := lt 2 3 (by decide) (by decide) hs
  have b1 : 0 < B 1 := by omega
  have u : B x ≤ B 2 := by
    rcases hx.eq_or_lt with e|e
    · rw [e]
    · exact (lt 2 x (by omega) e (by omega)).le
  have bound (w d : ℤ) (hw : 0 < w) (hd : -1 ≤ d ∧ d ≤ 1) :
      -w ≤ w*d ∧ w*d ≤ w := by
    have h : d = -1 ∨ d=0 ∨ d=1 := by omega
    rcases h with rfl|rfl|rfl <;> simp <;> omega
  have hsmall : -(B 1) < B x*b+B y*c ∧ B x*b+B y*c < B 1 := by
    by_cases h3 : 3 ≤ y
    · have v : B y ≤ B 3 := by
        rcases h3.eq_or_lt with e|e
        · rw [e]
        · exact (lt 3 y (by decide) e hy).le
      obtain ⟨_,_⟩ := bound _ _ bx bb
      obtain ⟨_,_⟩ := bound _ _ by' cc
      omega
    · have he : x=y := by omega
      -- At a doubled interior mark only the first channel is active.
      have h : -1 ≤ b+c ∧ b+c ≤ 1 := by
        have := inner he (by omega)
        omega
      rw [← he, ← mul_add]
      have := bound _ _ bx h
      omega
  have ha : a=0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have e := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) b1.le
      rw [mul_neg_one] at e
      omega
    · have e := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) b1.le
      rw [mul_one] at e
      omega
  rw [ha,mul_zero,zero_add] at eq
  refine ⟨ha,?_⟩
  rcases hxy.eq_or_lt with rfl|l
  · rw [← mul_add] at eq
    have z := (mul_eq_zero.mp eq).resolve_left bx.ne'
    have := noncancel rfl z
    omega
  · have := lt x y (by omega) l hy
    have w := bound _ _ by' cc
    have hb : b=0 := by
      have e : b=0 ∨ b=1 ∨ b= -1 := by omega
      rcases e with h|h|h <;> rw [h] at eq <;> simp only [mul_one,mul_neg_one,mul_zero] at eq <;> omega
    rw [hb,mul_zero,zero_add] at eq
    exact ⟨hb,(mul_eq_zero.mp eq).resolve_left by'.ne'⟩

/-- The two signed lower channels each carry one bit. If they have equal
weight they either count ordered indicators, or the second one is zero. -/
lemma channel (p : ℕ → ℕ) (s : ℕ) :
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  let Q (p : ℕ → ℕ) (s : ℕ) :=
    (I s (p 2+2)+I s (p 3+2)+I s (p 4+2),
     I s (p 0)+(if p 0=p 1 then I s (p 0+p 3+1) else I s (p 0+p 4+1)),
     I s (p 1)+(if p 0=p 1 then 0 else I s (p 1+p 2+1)))
  (0 ≤ (Q p s).2.1 ∧ (Q p s).2.1 ≤ 1) ∧
  (0 ≤ (Q p s).2.2 ∧ (Q p s).2.2 ≤ 1) ∧
  (s ≤ p 0 → (Q p s).2.1=I s (p 0)) ∧
  (s ≤ p 1 → (Q p s).2.2=I s (p 1)) ∧
  (p 0=p 1 → p 1<s → (Q p s).2.2=0) := by
  intro I Q
  simp only [Q,I]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> split_ifs <;> omega

lemma bin_signed {m n u : ℤ} (hu : u=1 ∨ u= -1) (hm : 0 ≤ m ∧ m ≤ 1) (hn : 0 ≤ n ∧ n ≤ 1) :
    -1 ≤ u*(m-n) ∧ u*(m-n) ≤ 1 := by
  rcases hu with rfl|rfl <;> simp <;> omega

lemma sign_pow (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ];rcases ih with h|h <;> simp [h]


lemma ord_ind (a b c d s : ℕ) (ab : a ≤ b) (cd : c ≤ d)
    (ha : s ≤ a) (hc : s ≤ c) :
    let I (n : ℕ) : ℤ := if s=n then 1 else 0
    I a-I c+(I b-I d)=0 → I a=I c := by
  intro I h
  simp only [I] at h ⊢
  split_ifs at h ⊢ <;> omega

lemma advance (a b s : ℕ) (e : min a s=min b s)
    (h : s ≤ a → s ≤ b → (if s=a then (1:ℤ) else 0)=(if s=b then 1 else 0)) :
    min a (s+1)=min b (s+1) := by
  by_cases l : a<s
  · omega
  have t := h (by omega) (by omega)
  split_ifs at t <;> omega

lemma shared (a b c d s : ℕ) (h0 : min a s=min c s) (h1 : min b s=min d s)
    (same : min a s=min b s) :
    (min b s<s → a=b ∧ c=d ∧ b<s ∧ d<s) ∧
    (¬ min b s<s → s ≤ a ∧ s ≤ b ∧ s ≤ c ∧ s ≤ d) := by omega

set_option maxHeartbeats 700000 in
lemma decode_layer (B : ℕ → ℤ) (s : ℕ) (hs : 3 ≤ s)
    (lead : B 2+B 3 < B 1) (tail : B s = 1)
    (lt : ∀ i j, 1 ≤ i → i < j → j ≤ s → B j < B i)
    (p q : ℕ → ℕ) (hp : 2 ≤ p 0) (ho : p 0 ≤ p 1)
    (_hr : 2 ≤ q 0) (ht : q 0 ≤ q 1)
    (h0 : min (p 0) s=min (q 0) s) (h1 : min (p 1) s=min (q 1) s) :
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  let Q (p : ℕ → ℕ) (s : ℕ) :=
    (I s (p 2+2)+I s (p 3+2)+I s (p 4+2),
     I s (p 0)+(if p 0=p 1 then I s (p 0+p 3+1) else I s (p 0+p 4+1)),
     I s (p 1)+(if p 0=p 1 then 0 else I s (p 1+p 2+1)))
  let x := min (p 0) s
  let y := min (p 1) s
  let u := (-1:ℤ)^(x+1) * (if x=y ∧ x<s then -1 else 1)
  let v := (-1:ℤ)^(y+1)
  B 1*((Q p s).1-(Q q s).1)+
        B x*(u*((Q p s).2.1-(Q q s).2.1))+B y*(v*((Q p s).2.2-(Q q s).2.2))=0 →
  Q p s=Q q s ∧ min (p 0) (s+1)=min (q 0) (s+1) ∧ min (p 1) (s+1)=min (q 1) (s+1) := by
  intro I Q x y u v eq
  have hu : u=1 ∨ u= -1 := by
    dsimp only [u]
    split <;> rcases sign_pow (x+1) with h|h <;> simp [h]
  have hv : v=1 ∨ v= -1 := sign_pow _
  have info (r : ℕ → ℕ) :
      (0 ≤ (Q r s).2.1 ∧ (Q r s).2.1 ≤ 1) ∧
      (0 ≤ (Q r s).2.2 ∧ (Q r s).2.2 ≤ 1) ∧
      (s ≤ r 0 → (Q r s).2.1=I s (r 0)) ∧
      (s ≤ r 1 → (Q r s).2.2=I s (r 1)) ∧
      (r 0=r 1 → r 1<s → (Q r s).2.2=0) := channel r s
  obtain ⟨pb,pc,px,py,pz⟩ := info p
  obtain ⟨qb,qc,qx,qy,qz⟩ := info q
  have hinner (h : x=y) (l : y<s) : v*((Q p s).2.2-(Q q s).2.2)=0 := by
    obtain ⟨aa,cc,bb,dd⟩ := (shared _ _ _ _ _ h0 h1 h).1 l
    rw [pz aa bb, qz cc dd, sub_self,mul_zero]
  have hnc (h : x=y) (e : u*((Q p s).2.1-(Q q s).2.1)+v*((Q p s).2.2-(Q q s).2.2)=0) :
      u*((Q p s).2.1-(Q q s).2.1)=0 := by
    by_cases l : y<s
    · rw [hinner h l,add_zero] at e
      exact e
    have huv : u=v := by simp [u,v,h,l]
    rw [huv, ← mul_add] at e
    have ve := (mul_eq_zero.mp e).resolve_left (show v≠0 by rcases hv with h|h <;> simp [h])
    obtain ⟨aa,bb,cc,dd⟩ := (shared _ _ _ _ _ h0 h1 h).2 l
    rw [px aa,qx cc,py bb,qy dd] at ve
    have ii : I s (p 0)=I s (q 0) := ord_ind _ _ _ _ _ ho ht aa cc ve
    rw [px aa,qx cc,ii,sub_self,mul_zero]
  have hxx : 2 ≤ x := le_min hp (by omega)
  have hxy : x ≤ y := min_le_min ho le_rfl
  have hyy : y ≤ s := min_le_right _ _
  obtain ⟨a,b,c⟩ := unpack B s x y hs hxx hxy hyy lead tail lt
    _ _ _ (bin_signed hu pb qb) (bin_signed hv pc qc) hinner hnc eq
  have ex := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left
    (show u≠0 by rcases hu with h|h <;> simp [h]))
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left
    (show v≠0 by rcases hv with h|h <;> simp [h]))
  refine ⟨Prod.ext (sub_eq_zero.mp a) (Prod.ext ex ey),advance _ _ _ h0 ?_,advance _ _ _ h1 ?_⟩
  · intro ap aq
    rw [px ap,qx aq] at ex
    exact ex
  · intro ap aq
    rw [py ap,qy aq] at ey
    exact ey

/-- Once every layer agrees, the middle gap resolves the equal-label case.
For distinct labels each opposite gap is read from its own channel. -/
lemma recover_coordinates (p q : ℕ → ℕ)
    (op : p 0=p 1 → p 2 ≤ p 4) (oq : q 0=q 1 → q 2 ≤ q 4)
    (tot : p 2+p 3+p 4=q 2+q 3+q 4)
    (hx : p 0=q 0) (hy : p 1=q 1) :
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  let Q (p : ℕ → ℕ) (s : ℕ) :=
    (I s (p 2+2)+I s (p 3+2)+I s (p 4+2),
     I s (p 0)+(if p 0=p 1 then I s (p 0+p 3+1) else I s (p 0+p 4+1)),
     I s (p 1)+(if p 0=p 1 then 0 else I s (p 1+p 2+1)))
  (∀ s, Q p s=Q q s) → p 2=q 2 ∧ p 3=q 3 ∧ p 4=q 4 := by
  intro I Q hall
  have u (s : ℕ) := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) (hall s)
  have v (s : ℕ) := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) (hall s)
  simp only [Q,hx,hy,add_right_inj] at u v
  by_cases h : q 0=q 1
  · simp only [h,if_true] at u
    have hm : p 3=q 3 := by
      have e := u (q 1+p 3+1)
      simp only [I,if_true] at e
      split_ifs at e <;> omega
    have hp := op (by omega)
    have hq := oq h
    have e (s : ℕ) : I s (p 2+2)+I s (p 4+2)=I s (q 2+2)+I s (q 4+2) := by
      have r := congrArg (fun t : ℤ × ℤ × ℤ => t.1) (hall s)
      simp only [Q,hm] at r
      omega
    have ha := e (min (p 2) (q 2)+2)
    simp only [I] at ha
    split_ifs at ha <;> omega
  · simp only [h,if_false] at u v
    have a := u (q 0+p 4+1)
    have b := v (q 1+p 2+1)
    simp only [I,if_true] at a b
    split_ifs at a b <;> omega

lemma rows_ext {D E : YoungDiagram} (e : D.rowLens=E.rowLens) : D=E := by
  apply YoungDiagram.equivListRowLens.injective
  exact Subtype.ext e

lemma rank_exists :
    ∃ f : ℕ → ℕ → ℕ → ℤ, (∀ z i, f z z i=if i=z then 1 else 0) ∧
    (∀ z k i, z ≤ k → f z (k+1) i=∑ j ∈ range (k+1), if k < i+j then f z k j else 0) := by
  let r (z : ℕ) : ℕ → ℕ → ℤ := Nat.rec (motive := fun _ => ℕ → ℤ)
    (fun i => if i=z then 1 else 0)
    (fun n prev i => ∑ j ∈ range (z+n+1), if z+n < i+j then prev j else 0)
  refine ⟨fun z k => r z (k-z),?_,?_⟩
  · intro z i
    change r z (z-z) i=if i=z then 1 else 0
    rw [Nat.sub_self]
    rfl
  · intro z k i h
    change r z (k+1-z) i=∑ j ∈ range (k+1), if k < i+j then r z (k-z) j else 0
    rw [show k+1-z=k-z+1 by omega]
    change (∑ j ∈ range (z+(k-z)+1), if z+(k-z) < i+j then r z (k-z) j else 0) = _
    rw [Nat.add_sub_of_le h]

theorem main : H1 → H2 → H3 → OMA.R_mo_444983_R2.H2 := by
  intro hbase law rest D E rect same
  by_cases key : ext D 2=(ext D 1-1)*ext D 1+4
  case neg => exact rest D E rect key same
  let W (p : ℕ → ℕ) :=
    List.replicate (p 2) 1 ++ [p 0] ++ List.replicate (p 3) 1 ++ [p 1] ++ List.replicate (p 4) 1
  let R (p : ℕ → ℕ) :=
    let l := (W p).zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun q => q.1 == 0)).map fun q => (l.drop q.2).count 1
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  let Q (p : ℕ → ℕ) (s : ℕ) :=
    (I s (p 2+2)+I s (p 3+2)+I s (p 4+2),
     I s (p 0)+(if p 0=p 1 then I s (p 0+p 3+1) else I s (p 0+p 4+1)),
     I s (p 1)+(if p 0=p 1 then 0 else I s (p 1+p 2+1)))
  obtain ⟨p,q,⟨hp,ho,op,tp,rp⟩,⟨hr,ht,oq,tq,rq⟩,hx,hy,low⟩ :=
    hbase D E key (fun k _ => same k)
  change R p=D.rowLens ∨ R p=D.transpose.rowLens at rp
  change R q=E.rowLens ∨ R q=E.transpose.rowLens at rq
  change ∀ k < 3, Q p k=Q q k at low
  have tot : p 2+p 3+p 4=q 2+q 3+q 4 := by rw [same] at tp;omega
  have even : Even (W p).length := by
    refine ⟨ext D 1-1,?_⟩
    simp only [W,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have size : (W p).length=(W q).length := by
    simp only [W,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  obtain ⟨f,init,step⟩ := rank_exists
  have all (s : ℕ) (hs : 3 ≤ s) :
      min (p 0) s=min (q 0) s ∧ min (p 1) s=min (q 1) s ∧ ∀ k<s, Q p k=Q q k := by
    induction s, hs using Nat.le_induction with
    | base => exact ⟨hx,hy,low⟩
    | succ s hs ih =>
      let B (z : ℕ) := ∑ i ∈ range (s+1), f z s i
      obtain ⟨ex,ey,old⟩ := ih
      have eq := law f init step D E p q s rp rq even size hp ho hr ht hs
        (fun k _ => same k) ex ey old
      obtain ⟨a,b,c⟩ := rank_bounds f init step s hs
      obtain ⟨l,r,t⟩ := decode_layer B s hs a b c p q hp ho hr ht ex ey eq
      refine ⟨r,t,?_⟩
      intro k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
      · subst k; exact l
      · exact old k e
  have hall (s : ℕ) : Q p s=Q q s := (all (s+3) (by omega)).2.2 s (by omega)
  obtain ⟨vx,vy,_⟩ := all (p 1+q 1+3) (by omega)
  have h0 : p 0=q 0 := by omega
  have h1 : p 1=q 1 := by omega
  obtain ⟨h2,h3,h4⟩ := recover_coordinates p q op oq tot h0 h1 hall
  have sameR : R p=R q := by simp only [R,W,h0,h1,h2,h3,h4]
  rcases rp with d|d <;> rcases rq with e|e
  · exact Or.inl (rows_ext (e.symm.trans (sameR.symm.trans d)))
  · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp
      (rows_ext (e.symm.trans (sameR.symm.trans d))))
  · exact Or.inr (rows_ext (e.symm.trans (sameR.symm.trans d)))
  · exact Or.inl (YoungDiagram.transpose_eq_iff.mp
      (rows_ext (e.symm.trans (sameR.symm.trans d))))
end OMA.R_mo_444983_R2_H2_R1
