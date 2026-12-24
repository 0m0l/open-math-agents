import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R2

-- Reduction wpc-kalai-3d-conjecture.R1.H2.R2.H2.R1 of step wpc-kalai-3d-conjecture.R1.H2.R2.H2
-- Credit: @rautej1

/-!
# A two-coordinate elimination for the ternary word bound

Work with actual words of cube sections. We use 0 for an interior
coordinate and ±1 for a marked coordinate. The proof gives the sharp
bound without the loss n+1 or a restriction on rank, conditional only
on the two statements below.

* H1 is a linear algebra fact about tight inequalities. It has a
  separate Lean proof at https://lefttoask.com/contribute/f4e99c72e96952d541cc .
* H2 is the open case. After omitting zero rows, each slab is essential.
  There is no product splitting and no line supported on one or two
  coordinates. In particular a coordinate representation of a minimal
  counterexample cannot have a pair of proportional Gale columns.

Suppose a line has direction (-t,1,0,...) after a choice of signs,
with 0 ≤ t ≤ 1. Keep all words of the section a=b. In the unequal
case give each word of a=-b two further words. The only possible
collision is resolved by moving just past an endpoint, retaining the
same tail. In the tied case a+b is invariant on the line. If nonzero,
each word of a=b=0 supplies six further words. Two are opposite
corners. Four are obtained by going to a coface on either side before
sliding to an edge. H1 ensures that the coface determines its original
word. In the flat case there are just the two corners to add.
All these arguments use relative interiors, including at ties.

This develops the ternary word approach of Eloitor in PR 261327 and
uses its strict triangle inequality idea in the final transfer.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1

open Module Finset Filter Topology

/-- A direction leaving a face, chosen to keep a maximal set of tight
inequalities. Its surviving equalities, together with the original level,
determine all the original equalities. -/
def H1 : Prop :=
  ∀ (I E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E]
    (p : I → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ), (∃ x, L x = 1) →
    ∀ z, L z = 0 → (∀ i, |p i z| ≤ 1) →
      ∃ v, L v = 1 ∧ (∀ i, |p i z| = 1 → p i z * p i v ≤ 0) ∧
        ∀ y, L y = 0 → (∀ i, |p i z| = 1 → p i v = 0 → p i y = 0) →
          ∀ i, |p i z| = 1 → p i y = 0

/-- The irreducible case. A nonzero vector needs at least three coordinates,
every nonzero row is essential, and the coordinate system admits no product split. -/
def H2 : Prop :=
  ∀ (I E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (q : I → E →ₗ[ℝ] ℝ),
    (∀ x, x ≠ 0 → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      q i x ≠ 0 ∧ q j x ≠ 0 ∧ q k x ≠ 0) →
    (∀ i, q i ≠ 0 → ∃ x, ∀ j, j ≠ i → |q j x| < |q i x|) →
    (∀ U V : Submodule ℝ E, U < ⊤ → V < ⊤ → U ⊔ V = ⊤ →
      ∃ i, (∃ x ∈ U, q i x ≠ 0) ∧ ∃ y ∈ V, q i y ≠ 0) →
    let c := fun r : ℝ => if |r| = 1 then r else 0
    ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧ (∀ j i, |q i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k

variable {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I]

lemma advance {x v : ℝ} (h : |x| ≤ 1) (hv : |x| = 1 → x*v ≤ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      |x+r*v| ≤ 1 ∧ (|x+r*v| = 1 → x+r*v = x ∧ v = 0) := by
  by_cases hv0 : v = 0
  · simp [hv0,h]
  have hc : ContinuousAt (fun r : ℝ => x+r*v) 0 := by fun_prop
  have ha := abs_le.mp h
  have low : ∀ᶠ r : ℝ in 𝓝[>] 0, -1 < x+r*v := by
    rcases ha.1.eq_or_lt with he|hl
    · subst x
      have hp := hv (by simp)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h' : 0 < v := lt_of_le_of_ne (by linarith) (Ne.symm hv0)
      exact lt_add_of_pos_right _ (mul_pos (show 0 < r from hr) h')
    exact (hc.tendsto.eventually (lt_mem_nhds (by simpa using hl : -1 < x+0*v))).filter_mono nhdsWithin_le_nhds
  have up : ∀ᶠ r : ℝ in 𝓝[>] 0, x+r*v < 1 := by
    rcases ha.2.eq_or_lt with he|hl
    · subst x
      have hp := hv (by simp)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h' : v < 0 := lt_of_le_of_ne (by linarith) hv0
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (show 0 < r from hr) h')
    exact (hc.tendsto.eventually (gt_mem_nhds (by simpa using hl : x+0*v < 1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [low,up] with r hl hu
  have hlt : |x+r*v| < 1 := abs_lt.mpr ⟨hl,hu⟩
  exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩

/-- An exposed word at level zero has a coface on the positive side
which still identifies that word on returning to level zero. -/
lemma positive_flag (pivot : H1) (p : I → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ)
    (hl : ∃ v, L v = 1) (z : E) (hz : L z = 0) (h : ∀ i, |p i z| ≤ 1) :
    ∃ x, 0 < L x ∧ L x < 2 ∧ (∀ i, |p i x| ≤ 1) ∧
      (∀ i, |p i x| = 1 → p i z = p i x) ∧
      ∀ y, L y = 0 → (∀ i, |p i x| = 1 → p i y = p i x) →
        ∀ i, |p i z| = 1 → p i y = p i z := by
  obtain ⟨v,hv,hd,hm⟩ := pivot I E p L hl z hz h
  have ev := Filter.eventually_all.mpr (fun i => advance (h i) (hd i))
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 2 :=
    (gt_mem_nhds (show (0:ℝ) < 2 by norm_num) : ∀ᶠ r : ℝ in 𝓝 0, r < 2).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨he,h2⟩,hr⟩ := ((ev.and small).and self_mem_nhdsWithin).exists
  let x := z + r • v
  have val (i) : p i x = p i z + r * p i v := by simp [x]
  have lk : L x = r := by simp [x,hz,hv]
  refine ⟨x,by rw [lk]; exact hr,by rw [lk]; exact h2,fun i => ?_,?_,?_⟩
  · rw [val]
    exact (he i).1
  · intro i
    rw [val]
    exact fun e => ((he i).2 e).1.symm
  intro y hy hb i hi
  have hy' : L (y-z) = 0 := by simp [hy,hz]
  have hv' (j) (hj : |p j z| = 1) (heq : p j v = 0) : p j (y-z) = 0 := by
    have e : p j x = p j z := by simp [val,heq]
    rw [map_sub,hb j (by rw [e];exact hj),e,sub_self]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hm _ hy' hv' i hi)

omit [Fintype I] in
lemma slide {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E} {t : ℝ}
    (hu : ∀ i, p i u = 0) (ha : a u = -t) (hb : b u = 1)
    (x : E) (r s : ℝ) (eq : a x + t * b x = r + t * s) :
    ∃ y, a y = r ∧ b y = s ∧ ∀ i, p i y = p i x := by
  refine ⟨x + (s - b x) • u,?_,?_,?_⟩
  · simp only [map_add,map_smul,smul_eq_mul,ha]
    linarith
  · simp [hb]
  intro i
  simp [hu]

lemma unit_ne {s : ℝ} (h : |s| = 1) : s ≠ 0 := by
  intro e
  simp [e] at h

lemma unit_sq {s : ℝ} (h : |s| = 1) : s*s = 1 := by
  rw [← sq,← sq_abs,h]
  norm_num

lemma sign_bit (b : Bool) : |if b then (1:ℝ) else -1| = 1 := by
  cases b <;> norm_num

lemma sign_inj {b c : Bool}
    (e : (if b then (1:ℝ) else -1) = if c then 1 else -1) : b = c := by
  cases b <;> cases c <;> norm_num at *

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

lemma tag_wall {x y : ℝ} (h : |x| = 1) (k : |y| ≤ 1) (eq : c x = c y) : y = x := by
  rw [unit x h] at eq
  rcases k.eq_or_lt with k|k
  · rwa [unit y k,eq_comm] at eq
  rw [inside y k] at eq
  exact (unit_ne h eq).elim

omit unit in
lemma tag_agree {x y : ℝ} (h : |x| ≤ 1) (k : |y| ≤ 1)
    (hx : |x| = 1 → y = x) (hy : |y| = 1 → x = y) : c x = c y := by
  rcases h.eq_or_lt with he|hl
  · rw [hx he]
  rcases k.eq_or_lt with ke|kl
  · rw [hy ke]
  rw [inside x hl,inside y kl]

lemma tag_flip {x : ℝ} (h : |x| ≤ 1) : c (-x) = -c x := by
  rcases h.eq_or_lt with he|hl
  · rw [unit (-x) (by rwa [abs_neg]),unit x he]
  rw [inside (-x) (by rwa [abs_neg]),inside x hl,neg_zero]

end

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

lemma cofaces (pivot : H1) (p : I → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ)
    (hl : ∃ v, L v = 1) {Z : Type} (z : Z → E) (hz : ∀ j, L (z j) = 0)
    (h : ∀ j i, |p i (z j)| ≤ 1)
    (inj : ∀ j k, (∀ i, c (p i (z j)) = c (p i (z k))) → j = k) :
    ∃ y : Z → E, (∀ j, 0 < L (y j) ∧ L (y j) < 2) ∧ (∀ j i, |p i (y j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (p i (y j)) = c (p i (y k))) → j = k := by
  choose y lo hi box prev det using fun j => positive_flag pivot p L hl (z j) (hz j) (h j)
  refine ⟨y,fun j => ⟨lo j, hi j⟩,box,?_⟩
  have recover (j k) (eq : ∀ i, c (p i (y j)) = c (p i (y k))) :
      ∀ i, |p i (z j)| = 1 → p i (z k) = p i (z j) := by
    refine det j (z k) (hz k) (fun i hi => ?_)
    have e := tag_wall unit inside hi (box k i) (eq i)
    exact (prev k i (by rwa [e])).trans e
  intro j k eq
  exact inj j k (fun i => tag_agree inside (h j i) (h k i)
    (recover j k eq i) (recover k j (fun i => (eq i).symm) i))

lemma light (pivot : H1) (p : I → E →ₗ[ℝ] ℝ) (a b : E →ₗ[ℝ] ℝ)
    (hl : ∃ v, (a+b) v = 1) {Z : Type} (z : Z → E) (hz : ∀ j, (a+b) (z j) = 0)
    (h : ∀ j i, |p i (z j)| ≤ 1)
    (inj : ∀ j k, (∀ i, c (p i (z j)) = c (p i (z k))) → j = k)
    (s : ℝ) (hs : |s| = 1) :
    ∃ y : Z → E, (∀ j, |a (y j) + b (y j) - s| < 1) ∧ (∀ j i, |p i (y j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (p i (y j)) = c (p i (y k))) → j = k := by
  obtain ⟨v,hv⟩ := hl
  have hn : ∃ v, (s • (a+b)) v = 1 := ⟨s • v,by simp only [LinearMap.smul_apply,map_smul,hv,smul_eq_mul,mul_one,unit_sq hs]⟩
  obtain ⟨y,hy,hbox,hj⟩ := cofaces unit inside pivot p (s • (a+b)) hn z
    (by intro j; simp only [LinearMap.smul_apply,hz j,smul_zero]) h inj
  refine ⟨y,fun j => ?_,hbox,hj⟩
  have hj := hy j
  simp only [LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] at hj
  apply abs_lt.mpr
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with rfl|rfl <;> constructor <;> linarith

end

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

lemma tied (pivot : H1) {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E}
    (hu : ∀ i, p i u = 0) (ha : a u = -1) (hb : b u = 1)
    (hl : ∃ v, (a+b) v = 1) {Z : Type} (z : Z → E) (hz : ∀ j, (a+b) (z j) = 0)
    (h : ∀ j i, |p i (z j)| ≤ 1)
    (inj : ∀ j k, (∀ i, c (p i (z j)) = c (p i (z k))) → j = k) :
    ∃ f : Bool × Fin 3 × Z → E,
      (∀ j, |a (f j)| ≤ 1 ∧ |b (f j)| ≤ 1 ∧ (∀ i, |p i (f j)| ≤ 1) ∧ c (a (f j)) ≠ c (b (f j))) ∧
      ∀ j k, c (a (f j)) = c (a (f k)) → c (b (f j)) = c (b (f k)) →
        (∀ i, c (p i (f j)) = c (p i (f k))) → j = k := by
  let s (e : Bool) : ℝ := if e then 1 else -1
  have one (e : Bool) : |s e| = 1 := sign_bit e
  choose y ly by' iy using fun e => light unit inside pivot p a b hl z hz h inj (s e) (one e)
  let A (e : Bool) (k : Fin 3) := if k.val = 2 then 0 else s e
  let B (e : Bool) (k : Fin 3) := if k.val = 0 then -s e else if k.val = 1 then 0 else s e
  let W (e : Bool) (k : Fin 3) (j : Z) := if k = 0 then z j else y e j
  have lift (l : Bool × Fin 3 × Z) :
      ∃ x, |a x| ≤ 1 ∧ |b x| ≤ 1 ∧ c (a x) = A l.1 l.2.1 ∧ c (b x) = B l.1 l.2.1 ∧
        ∀ i, p i x = p i (W l.1 l.2.1 l.2.2) := by
    rcases l with ⟨e,k,j⟩
    have e1 := one e
    have e2 : |-s e| = 1 := by rw [abs_neg,e1]
    have se := unit _ e1
    have sn := unit _ e2
    have q := ly e j
    fin_cases k
    · obtain ⟨x,xa,xb,xp⟩ := slide hu ha hb (z j) (s e) (-s e) (by
        have h0 := hz j; simp only [LinearMap.add_apply] at h0; linarith)
      exact ⟨x,by rw [xa,e1],by rw [xb,e2],by rw [xa,se]; rfl,
        by rw [xb,sn]; rfl,xp⟩
    · obtain ⟨x,xa,xb,xp⟩ := slide hu ha hb (y e j) (s e) (a (y e j)+b (y e j)-s e) (by ring)
      exact ⟨x,by rw [xa,e1],by rw [xb];exact q.le,by rw [xa,se]; rfl,
        by rw [xb,inside _ q]; rfl,xp⟩
    obtain ⟨x,xa,xb,xp⟩ := slide hu ha hb (y e j) (a (y e j)+b (y e j)-s e) (s e) (by ring)
    exact ⟨x,by rw [xa];exact q.le,by rw [xb,e1],by rw [xa,inside _ q]; rfl,
      by rw [xb,se]; rfl,xp⟩
  choose f hfa hfb fa fb fp using lift
  refine ⟨f,fun l => ⟨hfa l,hfb l,?_,?_⟩,?_⟩
  · intro i
    rw [fp]
    unfold W
    split
    · exact h _ _
    exact by' _ _ _
  · rw [fa,fb]
    rcases l with ⟨e,k,j⟩
    fin_cases k <;> cases e <;> norm_num [A,B,s]
  rintro ⟨e,k,j⟩ ⟨d,l,m⟩ ea eb ec
  rw [fa,fa] at ea
  rw [fb,fb] at eb
  have hd : e = d ∧ k = l := by
    revert ea eb
    fin_cases k <;> fin_cases l <;> cases e <;> cases d <;> norm_num [A,B,s]
  obtain ⟨rfl,rfl⟩ := hd
  simp only [fp] at ec
  have hidx : j = m := by
    by_cases hk : k = 0
    · simp only [W,if_pos hk] at ec
      exact inj _ _ ec
    simp only [W,if_neg hk] at ec
    exact iy e _ _ ec
  rw [hidx]

end

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

/-- At the end of the shorter diagonal, if the same tail also occurs over
an interior point, move a little farther with that tail, then slide to a side. -/
lemma push_end {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E} {t : ℝ}
    (hu : ∀ i, p i u = 0) (ha : a u = -t) (hb : b u = 1) (ht : 0 < t) (hs : t < 1)
    {x y : E} (ex : b x = -a x) (ey : b y = -a y) (hx : |a x| = 1) (hy : |a y| < 1)
    (box : ∀ i, |p i x| ≤ 1) (boxy : ∀ i, |p i y| ≤ 1)
    (same : ∀ i, c (p i x) = c (p i y)) :
    ∃ z, a z = a x ∧ |b z| < 1 ∧ (∀ i, |p i z| ≤ 1) ∧ ∀ i, c (p i z) = c (p i x) := by
  let v := x - y
  have act (i) (hi : |p i x| = 1) : p i v = 0 := by
    simp [v,tag_wall unit inside hi (boxy i) (same i)]
  have ev := Filter.eventually_all.mpr
    (fun i => advance (v := p i v) (box i) (fun hi => by rw [act i hi,mul_zero]))
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < t :=
    (gt_mem_nhds ht : ∀ᶠ r : ℝ in 𝓝 0, r < t).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨he,h2⟩,hr⟩ := ((ev.and small).and self_mem_nhdsWithin).exists
  change 0 < r at hr
  let B := -a x + (r * (1-t) * (a x-a y)) / t
  have hB : |B| < 1 := by
    have H := abs_lt.mp hy
    have hpos : 0 < r * (1-t) := mul_pos hr (by linarith)
    have hlt : r*(1-t) < t := by nlinarith
    unfold B
    rw [abs_lt]
    have xu := mul_lt_mul_of_pos_left H.2 hpos
    have xl := mul_lt_mul_of_pos_left H.1 hpos
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with h|h <;>
      rw [h] <;> constructor <;> field_simp <;> linarith
  let w := x + r • v
  obtain ⟨z,za,zb,zp⟩ := slide hu ha hb w (a x) B (by
    simp only [w,v,B,map_add,map_smul,map_sub,smul_eq_mul,ex,ey]
    field_simp
    ring)
  refine ⟨z,za,by rwa [zb],?_,?_⟩
  · intro i
    simpa only [zp,w,map_add,map_smul,smul_eq_mul] using (he i).1
  intro i
  rw [zp,show p i w = p i x + r * p i v by simp [w]]
  exact tag_agree inside (he i).1 (box i) (fun h => ((he i).2 h).1.symm)
    (fun h => by simp [act i h])

end

lemma decode {d e : ℝ} {a b : Bool} (T : Prop) [Decidable T]
    (hd : d = 0 → T) (he : e = 0 → T)
    (ha : (if d = 0 then 0 else if a then d else if T then d else 0) =
      (if e = 0 then 0 else if b then e else if T then e else 0))
    (hb : (if d = 0 then (if a then 1 else -1) else if a then -d else if T then 0 else d) =
      (if e = 0 then (if b then 1 else -1) else if b then -e else if T then 0 else e)) :
    d = e ∧ a = b := by
  by_cases h : T
  · have eq : d = e := by
      have hh (z : ℝ) : (if z = 0 then 0 else z) = z := by split <;> simp [*]
      simpa only [if_pos h,ite_self,hh] using ha
    subst e
    by_cases h0 : d = 0
    · exact ⟨rfl, sign_inj (by simpa only [if_pos h0] using hb)⟩
    cases a <;> cases b <;> simp [h,h0] at hb ⊢
  have hd' := mt hd h
  have he' := mt he h
  cases a <;> cases b <;> simp [hd',he',h,Ne.symm he'] at ha hb ⊢ <;> assumption

lemma sign_abs {x t s : ℝ} (ht : 0 ≤ t) (hs : t < 1) (hx : |x| < 1) (he : |s| = 1) :
    |(1-t)*x - t*s| < 1 := by
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hs),abs_of_nonneg ht,he]
  nlinarith [mul_lt_mul_of_pos_left hx (sub_pos.mpr hs)]

lemma sign_inner {x t : ℝ} (ht : 0 < t) (hs : t < 1) (hx : |x| = 1) :
    |(1-2*t)*x| < 1 := by
  rw [abs_mul,hx,mul_one,abs_lt]
  constructor <;> linarith

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

/-- Two lifts for every word on the short diagonal. The allocation of a
side to an endpoint depends on whether the same tail occurs in the middle. -/
lemma unequal {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E} {t : ℝ}
    (hu : ∀ i, p i u = 0) (ha : a u = -t) (hb : b u = 1) (ht : 0 ≤ t) (hs : t < 1)
    {Z : Type} (z : Z → E) (hz : ∀ j, b (z j) = -a (z j)) (box : ∀ j, |a (z j)| ≤ 1)
    (h : ∀ j i, |p i (z j)| ≤ 1)
    (inj : ∀ j k, c (a (z j)) = c (a (z k)) → (∀ i, c (p i (z j)) = c (p i (z k))) → j = k) :
    ∃ f : Bool × Z → E,
      (∀ j, |a (f j)| ≤ 1 ∧ |b (f j)| ≤ 1 ∧ (∀ i, |p i (f j)| ≤ 1) ∧ c (a (f j)) ≠ c (b (f j))) ∧
      ∀ j k, c (a (f j)) = c (a (f k)) → c (b (f j)) = c (b (f k)) →
        (∀ i, c (p i (f j)) = c (p i (f k))) → j = k := by
  classical
  let d (j) := c (a (z j))
  let T (j) := t = 0 ∨ ∃ k, |a (z k)| < 1 ∧ ∀ i, c (p i (z j)) = c (p i (z k))
  have neutral (j) (hd : d j = 0) : T j := by
    refine Or.inr ⟨j,?_,fun _ => rfl⟩
    refine (box j).lt_of_ne (fun he => ?_)
    exact unit_ne he ((unit _ he).symm.trans hd)
  let A (e : Bool) (j) := if d j = 0 then 0 else if e then d j else if T j then d j else 0
  let B (e : Bool) (j) := if d j = 0 then (if e then 1 else -1) else
    if e then - d j else if T j then 0 else d j
  have lift (l : Bool × Z) :
      ∃ x, |a x| ≤ 1 ∧ |b x| ≤ 1 ∧ c (a x) = A l.1 l.2 ∧ c (b x) = B l.1 l.2 ∧
        (∀ i, |p i x| ≤ 1) ∧ ∀ i, c (p i x) = c (p i (z l.2)) := by
    rcases l with ⟨e,j⟩
    change ∃ x, |a x| ≤ 1 ∧ |b x| ≤ 1 ∧ c (a x) = A e j ∧ c (b x) = B e j ∧
        (∀ i, |p i x| ≤ 1) ∧ ∀ i, c (p i x) = c (p i (z j))
    rcases (box j).lt_or_eq with hj|hj
    · let s := if e then (1:ℝ) else -1
      have he : |s| = 1 := sign_bit e
      have hd : d j = 0 := inside _ hj
      have hp := sign_abs ht hs hj he
      obtain ⟨x,xa,xb,xp⟩ := slide hu ha hb (z j) ((1-t)*a (z j) - t*s) s
        (by rw [hz]; ring)
      exact ⟨x,by rw [xa]; exact hp.le,by rw [xb,he],by simp [A,hd,xa,inside _ hp],
        by rw [xb,unit _ he];simp [B,hd,s],fun i => by rw [xp];exact h j i,fun i => by rw [xp]⟩
    have ed : d j = a (z j) := unit _ hj
    have hn : d j ≠ 0 := by rw [ed];exact unit_ne hj
    cases e
    · by_cases H : T j
      · have take : ∃ x, a x = a (z j) ∧ |b x| < 1 ∧ (∀ i, |p i x| ≤ 1) ∧
            ∀ i, c (p i x) = c (p i (z j)) := by
          by_cases h0 : t = 0
          · obtain ⟨x,xa,xb,xp⟩ := slide hu ha hb (z j) (a (z j)) 0 (by simp [h0])
            exact ⟨x,xa,by rw [xb];norm_num,fun i => by rw [xp];exact h j i,fun i => by rw [xp]⟩
          obtain ⟨k,hk,hjk⟩ := H.resolve_left h0
          exact push_end unit inside hu ha hb (ht.lt_of_ne (Ne.symm h0)) hs
            (hz j) (hz k) hj hk (h j) (h k) hjk
        obtain ⟨x,xa,xb,xp,xe⟩ := take
        exact ⟨x,by rw [xa,hj],xb.le,by rw [xa];simp only [A,if_neg hn,Bool.false_eq_true,if_false,if_pos H]; rfl,by simp [B,hn,H,inside _ xb],xp,xe⟩
      have h0 : 0 < t := ht.lt_of_ne (fun he => H (Or.inl he.symm))
      have hp := sign_inner h0 hs hj
      obtain ⟨x,xa,xb,xp⟩ := slide hu ha hb (z j) ((1-2*t)*a (z j)) (a (z j))
        (by rw [hz];ring)
      exact ⟨x,by rw [xa]; exact hp.le,by rw [xb,hj],by simp [A,hn,H,xa,inside _ hp],
        by rw [xb];simp only [B,if_neg hn,Bool.false_eq_true,if_false,if_neg H]; rfl,
        fun i => by rw [xp];exact h j i,fun i => by rw [xp]⟩
    exact ⟨z j,hj.le,by rw [hz,abs_neg,hj],by simp only [A,if_neg hn,if_true]; rfl,
      by rw [hz,tag_flip unit inside (box j)];simp only [B,if_neg hn,if_true]; rfl,h j,fun _ => rfl⟩
  choose f hfa hfb fa fb bp fp using lift
  refine ⟨f,fun l => ⟨hfa l,hfb l,bp l,?_⟩,?_⟩
  · rw [fa,fb]
    rcases l with ⟨e,j⟩
    change A e j ≠ B e j
    by_cases h0 : d j = 0
    · cases e <;> norm_num [A,B,h0]
    cases e
    · by_cases hq : T j <;> simp [A,B,h0,Ne.symm h0,hq]
    simp only [A,B,if_neg h0,if_true]
    intro he
    exact h0 (by linarith)
  rintro ⟨e,j⟩ ⟨e',k⟩ ea eb ec
  simp only [fa,A] at ea
  simp only [fb,B] at eb
  simp only [fp] at ec
  have eqT : T j = T k := by
    unfold T
    simp only [ec]
  simp only [← eqT] at ea eb
  have N : d k = 0 → T j := fun h0 => by rw [eqT];exact neutral k h0
  obtain ⟨hd,rfl⟩ := decode _ (neutral j) N ea eb
  rw [inj j k hd ec]

end

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

omit inside in
lemma flat {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E}
    (hu : ∀ i, p i u = 0) (ha : a u = -1) (hb : b u = 1)
    {Z : Type} (z : Z → E) (hz : ∀ j, (a+b) (z j) = 0) (h : ∀ j i, |p i (z j)| ≤ 1)
    (inj : ∀ j k, (∀ i, c (p i (z j)) = c (p i (z k))) → j = k) :
    ∃ f : Bool × Z → E,
      (∀ j, |a (f j)| ≤ 1 ∧ |b (f j)| ≤ 1 ∧ (∀ i, |p i (f j)| ≤ 1) ∧ c (a (f j)) ≠ c (b (f j))) ∧
      ∀ j k, c (a (f j)) = c (a (f k)) → c (b (f j)) = c (b (f k)) →
        (∀ i, c (p i (f j)) = c (p i (f k))) → j = k := by
  let s (e : Bool) : ℝ := if e then 1 else -1
  choose f fa fb fp using fun (l : Bool × Z) =>
    slide hu ha hb (z l.2) (s l.1) (-s l.1) (by
      have h0 := hz l.2; simp only [LinearMap.add_apply] at h0; linarith)
  have he (j) : |a (f j)| = 1 := by rw [fa];exact sign_bit _
  have hf (j) : |b (f j)| = 1 := by rw [fb,abs_neg];exact sign_bit _
  refine ⟨f,fun j => ⟨(he j).le,(hf j).le,fun i => by rw [fp]; exact h _ _,?_⟩,?_⟩
  · rw [unit _ (he j),unit _ (hf j),fa,fb]
    intro e
    exact unit_ne (sign_bit j.1) (show s j.1 = 0 by linarith)
  intro j k e _ eq
  rw [unit _ (he j),unit _ (he k),fa,fa] at e
  simp only [fp] at eq
  exact Prod.ext (sign_inj e) (inj _ _ eq)
end

lemma lost_one [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℝ) :
    finrank ℝ E ≤ finrank ℝ L.ker + 1 := by
  have h := L.range.finrank_le
  rw [Module.finrank_self] at h
  have := L.finrank_range_add_finrank_ker
  omega

lemma pow_one {x d : ℕ} (h : d ≤ x + 1) : 3 ^ d ≤ 3 * 3 ^ x := by
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

lemma genuine {L : E →ₗ[ℝ] ℝ} {u : E} (h : L u ≠ 0) : L.ker < ⊤ := by
  refine lt_top_iff_ne_top.mpr (fun e => ?_)
  exact h (LinearMap.mem_ker.mp (show u ∈ L.ker from by rw [e];exact Submodule.mem_top))

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

private lemma outside [FiniteDimensional ℝ E] (pivot : H1)
    {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E} {t : ℝ}
    (hu : ∀ i, p i u = 0) (ha : a u = -t) (hb : b u = 1) (ht : 0 ≤ t) (hs : t ≤ 1)
    (ih : ∀ (S : Submodule ℝ E), S < ⊤ →
      ∃ (A : Type) (_ : Fintype A) (z : A → E),
        3 ^ finrank ℝ S ≤ Fintype.card A ∧ (∀ j, z j ∈ S) ∧
        (∀ j, |a (z j)| ≤ 1 ∧ |b (z j)| ≤ 1 ∧ ∀ i, |p i (z j)| ≤ 1) ∧
        ∀ j k, c (a (z j)) = c (a (z k)) → c (b (z j)) = c (b (z k)) →
          (∀ i, c (p i (z j)) = c (p i (z k))) → j = k) :
    ∃ (B : Type) (_ : Fintype B) (f : B → E),
      2 * 3 ^ finrank ℝ E ≤ 3 * Fintype.card B ∧
      (∀ j, |a (f j)| ≤ 1 ∧ |b (f j)| ≤ 1 ∧ (∀ i, |p i (f j)| ≤ 1) ∧ c (a (f j)) ≠ c (b (f j))) ∧
      ∀ j k, c (a (f j)) = c (a (f k)) → c (b (f j)) = c (b (f k)) →
        (∀ i, c (p i (f j)) = c (p i (f k))) → j = k := by
  classical
  rcases hs.lt_or_eq with hs|rfl
  · have ne : (a+b) u ≠ 0 := by rw [LinearMap.add_apply,ha,hb];linarith
    obtain ⟨Z,inst,z,card,mem,box,inj⟩ := ih _ (genuine ne)
    have hz (j) : b (z j) = -a (z j) := by
      have hh := LinearMap.mem_ker.mp (mem j)
      rw [LinearMap.add_apply] at hh
      linarith
    have ids (j k) (ea : c (a (z j)) = c (a (z k)))
        (e : ∀ i, c (p i (z j)) = c (p i (z k))) : j = k := by
      apply inj j k ea _ e
      rw [hz,hz,tag_flip unit inside (box j).1,tag_flip unit inside (box k).1,ea]
    obtain ⟨f,hf,hi⟩ := unequal unit inside hu ha hb ht hs z hz
      (fun j => (box j).1) (fun j => (box j).2.2) ids
    refine ⟨_,inferInstance,f,?_,hf,hi⟩
    rw [Fintype.card_prod,Fintype.card_bool]
    have := pow_one (lost_one (a+b))
    omega
  by_cases hn : ∃ v, (a+b) v = 1
  · let S := a.ker ⊓ b.ker
    have ls : S < ⊤ := lt_of_le_of_lt inf_le_right (genuine (show b u ≠ 0 by rw [hb];norm_num))
    obtain ⟨Z,inst,z,card,mem,box,inj⟩ := ih S ls
    have az (j) : a (z j) = 0 := LinearMap.mem_ker.mp (mem j).1
    have bz (j) : b (z j) = 0 := LinearMap.mem_ker.mp (mem j).2
    have eq (j) : (a+b) (z j) = 0 := by simp [az,bz]
    obtain ⟨f,hf,hi⟩ := tied unit inside pivot hu ha hb hn z eq (fun j => (box j).2.2)
      (fun j k => inj j k (by rw [az,az]) (by rw [bz,bz]))
    refine ⟨_,inferInstance,f,?_,hf,hi⟩
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have l : finrank ℝ E ≤ finrank ℝ S + 2 := by
      have t := Submodule.finrank_sup_add_finrank_inf_eq a.ker b.ker
      have le := (a.ker ⊔ b.ker).finrank_le
      have la := lost_one a
      have lb := lost_one b
      unfold S
      omega
    have hr : 3 ^ finrank ℝ E ≤ 3 ^ (finrank ℝ S + 2) :=
      Nat.pow_le_pow_right (by decide) l
    rw [pow_add] at hr
    omega
  have ident (x) : (a+b) x = 0 := by
    by_contra ht
    exact hn ⟨((a+b) x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht]⟩
  have ne : b u ≠ 0 := by rw [hb];norm_num
  obtain ⟨Z,inst,z,card,mem,box,inj⟩ := ih _ (genuine ne)
  have bz (j) : b (z j) = 0 := LinearMap.mem_ker.mp (mem j)
  have az (j) : a (z j) = 0 := by simpa [bz] using ident (z j)
  obtain ⟨f,hf,hi⟩ := flat unit hu ha hb z (fun _ => ident _)
    (fun j => (box j).2.2) (fun j k => inj j k (by rw [az,az]) (by rw [bz,bz]))
  refine ⟨_,inferInstance,f,?_,hf,hi⟩
  rw [Fintype.card_prod,Fintype.card_bool]
  have := pow_one (lost_one b)
  omega

/-- Eliminate a direction supported on at most two coordinates,
including equal weights, without losing any factor in the face count. -/
lemma glue [FiniteDimensional ℝ E] (pivot : H1)
    {p : I → E →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ} {u : E} {t : ℝ}
    (hu : ∀ i, p i u = 0) (ha : a u = -t) (hb : b u = 1) (ht : 0 ≤ t) (hs : t ≤ 1)
    (ih : ∀ (S : Submodule ℝ E), S < ⊤ →
      ∃ (A : Type) (_ : Fintype A) (z : A → E),
        3 ^ finrank ℝ S ≤ Fintype.card A ∧ (∀ j, z j ∈ S) ∧
        (∀ j, |a (z j)| ≤ 1 ∧ |b (z j)| ≤ 1 ∧ ∀ i, |p i (z j)| ≤ 1) ∧
        ∀ j k, c (a (z j)) = c (a (z k)) → c (b (z j)) = c (b (z k)) →
          (∀ i, c (p i (z j)) = c (p i (z k))) → j = k) :
    ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧
      (∀ j, |a (z j)| ≤ 1 ∧ |b (z j)| ≤ 1 ∧ ∀ i, |p i (z j)| ≤ 1) ∧
      ∀ j k, c (a (z j)) = c (a (z k)) → c (b (z j)) = c (b (z k)) →
        (∀ i, c (p i (z j)) = c (p i (z k))) → j = k := by
  obtain ⟨B,instB,f,hc,hf,hi⟩ := outside unit inside pivot hu ha hb ht hs ih
  have ne : (a-b) u ≠ 0 := by rw [LinearMap.sub_apply,ha,hb];linarith
  obtain ⟨A,instA,z,card,mem,box,inj⟩ := ih _ (genuine ne)
  have hz (j) : a (z j) = b (z j) := sub_eq_zero.mp (LinearMap.mem_ker.mp (mem j))
  refine ⟨A ⊕ B,inferInstance,Sum.elim z f,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    have := pow_one (lost_one (a-b))
    omega
  · rintro (j|j)
    · exact box j
    exact ⟨(hf j).1,(hf j).2.1,(hf j).2.2.1⟩
  rintro (j|j) (k|k) ea eb ep <;> simp only [Sum.elim_inl,Sum.elim_inr] at ea eb ep
  · exact congrArg Sum.inl (inj j k ea eb ep)
  · exact ((hf k).2.2.2 (by rw [← ea,← eb,hz])).elim
  · exact ((hf j).2.2.2 (by rw [ea,eb,hz])).elim
  exact congrArg Sum.inr (hi j k ea eb ep)

end

lemma orient [Nontrivial I] (q : I → E →ₗ[ℝ] ℝ)
    (inj : (∀ x, (∀ i, q i x = 0) → x = 0)) (few : ¬ (∀ x, x ≠ 0 → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      q i x ≠ 0 ∧ q j x ≠ 0 ∧ q k x ≠ 0)) :
    ∃ (i j : I) (u : E) (t : ℝ) (a : E →ₗ[ℝ] ℝ),
      i ≠ j ∧ q j u = 1 ∧ a u = -t ∧ 0 ≤ t ∧ t ≤ 1 ∧ (a = q i ∨ a = -q i) ∧
        ∀ k, k ≠ i → k ≠ j → q k u = 0 := by
  classical
  push Not at few
  obtain ⟨x,nx,hx⟩ := few
  obtain ⟨j,_,hm⟩ := exists_max_image univ (fun j => |q j x|) univ_nonempty
  have hn : q j x ≠ 0 := by
    intro he
    exact nx (inj x fun i => abs_nonpos_iff.mp (by simpa only [he,abs_zero] using hm i (mem_univ i)))
  have chooseTwo : ∃ i, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → q k x = 0 := by
    by_cases h : ∃ i, i ≠ j ∧ q i x ≠ 0
    · obtain ⟨i,hi,e⟩ := h
      exact ⟨i,hi,fun k hki hkj => hx i j k hi (Ne.symm hki) (Ne.symm hkj) e hn⟩
    obtain ⟨i,hi⟩ := exists_ne j
    exact ⟨i,hi,fun k _ hk => Classical.byContradiction fun e => h ⟨k,hk,e⟩⟩
  obtain ⟨i,ij,hi⟩ := chooseTwo
  let u := (q j x)⁻¹ • x
  have eq (k) : q k u = q k x / q j x := by simp [u,div_eq_inv_mul]
  have hu : q j u = 1 := by rw [eq,div_self hn]
  have hk (k) (e : k ≠ i) (f : k ≠ j) : q k u = 0 := by rw [eq,hi k e f,zero_div]
  have hr : |q i u| ≤ 1 := by
    rw [eq,abs_div]
    exact (div_le_one (abs_pos.mpr hn)).mpr (hm i (mem_univ _))
  rcases le_total (q i u) 0 with h|h
  · exact ⟨i,j,u,|q i u|,q i,ij,hu,by rw [abs_of_nonpos h,neg_neg],
      abs_nonneg _,hr,Or.inl rfl,hk⟩
  exact ⟨i,j,u,|q i u|,-q i,ij,hu,by rw [abs_of_nonneg h,LinearMap.neg_apply],
    abs_nonneg _,hr,Or.inr rfl,hk⟩

section
variable {c : ℝ → ℝ} (unit : ∀ t, |t| = 1 → c t = t) (inside : ∀ t, |t| < 1 → c t = 0)
include unit inside

lemma delete_pair [Nontrivial I] [FiniteDimensional ℝ E] (pivot : H1)
    (q : I → E →ₗ[ℝ] ℝ) (inj : (∀ x, (∀ i, q i x = 0) → x = 0)) (few : ¬ (∀ x, x ≠ 0 → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      q i x ≠ 0 ∧ q j x ≠ 0 ∧ q k x ≠ 0))
    (ih : ∀ (S : Submodule ℝ E), S < ⊤ →
      ∃ (A : Type) (_ : Fintype A) (z : A → E),
        3 ^ finrank ℝ S ≤ Fintype.card A ∧ (∀ j, z j ∈ S) ∧
        (∀ j i, |q i (z j)| ≤ 1) ∧
        ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k) :
    ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧ (∀ j i, |q i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k := by
  classical
  obtain ⟨i,j,u,t,a,ij,hb,ha,ht,hs,sign,tail⟩ := orient q inj few
  let b := q j
  let p (k) : E →ₗ[ℝ] ℝ := if k = i ∨ k = j then 0 else q k
  have hu (k) : p k u = 0 := by
    unfold p
    split
    · rfl
    rename_i h
    exact tail k (fun e => h (.inl e)) (fun e => h (.inr e))
  have hi (x) : |a x| = |q i x| := by
    rcases sign with h|h <;> simp [h]
  have change_sign (x y) (hx : |q i x| ≤ 1) (hy : |q i y| ≤ 1) :
      c (a x) = c (a y) ↔ c (q i x) = c (q i y) := by
    rcases sign with h|h
    · rw [h]
    rw [h,LinearMap.neg_apply,LinearMap.neg_apply,tag_flip unit inside hx,tag_flip unit inside hy,neg_inj]
  have step : ∀ (S : Submodule ℝ E), S < ⊤ →
      ∃ (A : Type) (_ : Fintype A) (z : A → E),
        3 ^ finrank ℝ S ≤ Fintype.card A ∧ (∀ j, z j ∈ S) ∧
        (∀ j, |a (z j)| ≤ 1 ∧ |b (z j)| ≤ 1 ∧ ∀ i, |p i (z j)| ≤ 1) ∧
        ∀ j k, c (a (z j)) = c (a (z k)) → c (b (z j)) = c (b (z k)) →
          (∀ i, c (p i (z j)) = c (p i (z k))) → j = k := by
    intro S lt
    obtain ⟨A,inst,z,card,mem,box,sep⟩ := ih S lt
    refine ⟨A,inst,z,card,mem,fun l => ⟨by rw [hi]; exact box l i,box l j,?_⟩,?_⟩
    · intro k
      unfold p
      split
      · simp
      exact box _ _
    intro x y he hf hg
    apply sep x y
    intro k
    by_cases hk : k = i
    · rw [hk]
      exact (change_sign _ _ (box x i) (box y i)).mp he
    by_cases hkj : k = j
    · rw [hkj]
      exact hf
    simpa [p,hk,hkj] using hg k
  obtain ⟨A,inst,z,card,box,sep⟩ := glue unit inside pivot hu ha hb ht hs step
  have all (l k) : |q k (z l)| ≤ 1 := by
    by_cases hk : k = i
    · rw [hk,← hi]
      exact (box l).1
    by_cases hkj : k = j
    · rw [hkj]
      exact (box l).2.1
    simpa [p,hk,hkj] using (box l).2.2 k
  refine ⟨A,inst,z,card,all,?_⟩
  intro l m he
  refine sep l m ((change_sign _ _ (all l i) (all m i)).mpr (he i)) (he j) (fun k => ?_)
  unfold p
  split
  · rfl
  exact he k

end

omit [Fintype I] in
lemma factors [FiniteDimensional ℝ E] {c : ℝ → ℝ} (q : I → E →ₗ[ℝ] ℝ)
    (part : ¬ (∀ U V : Submodule ℝ E, U < ⊤ → V < ⊤ → U ⊔ V = ⊤ →
      ∃ i, (∃ x ∈ U, q i x ≠ 0) ∧ ∃ y ∈ V, q i y ≠ 0)) (ih : ∀ (S : Submodule ℝ E), S < ⊤ →
      ∃ (A : Type) (_ : Fintype A) (z : A → E),
        3 ^ finrank ℝ S ≤ Fintype.card A ∧ (∀ j, z j ∈ S) ∧
        (∀ j i, |q i (z j)| ≤ 1) ∧
        ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k) :
    ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧ (∀ j i, |q i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k := by
  classical
  push Not at part
  obtain ⟨U,V,lt,lt',span,both⟩ := part
  have split (i) : (∀ x ∈ U, q i x = 0) ∨ ∀ y ∈ V, q i y = 0 := by
    by_cases h : ∃ x ∈ U, q i x ≠ 0
    · exact Or.inr (both i h)
    push Not at h
    exact Or.inl h
  obtain ⟨A,instA,x,nx,mx,bx,sx⟩ := ih U lt
  obtain ⟨B,instB,y,ny,my,by',sy⟩ := ih V lt'
  refine ⟨A × B,inferInstance,fun l => x l.1 + y l.2,?_,?_,?_⟩
  · have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [span] at h
    simp only [finrank_top] at h
    rw [Fintype.card_prod]
    refine le_trans (b := 3^(finrank ℝ U + finrank ℝ V)) ?_ ?_
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add]
    exact Nat.mul_le_mul nx ny
  · intro l i
    rw [map_add]
    rcases split i with h|h
    · rw [h _ (mx l.1),zero_add]
      exact by' _ _
    rw [h _ (my l.2),add_zero]
    exact bx _ _
  intro l m e
  apply Prod.ext
  · apply sx
    intro i
    rcases split i with h|h
    · rw [h _ (mx l.1),h _ (mx m.1)]
    simpa only [map_add,h _ (my l.2),h _ (my m.2),add_zero] using e i
  apply sy
  intro i
  rcases split i with h|h
  · simpa only [map_add,h _ (mx l.1),h _ (mx m.1),zero_add] using e i
  rw [h _ (my l.2),h _ (my m.2)]

open scoped Classical in
lemma remove_row [FiniteDimensional ℝ E] {c : ℝ → ℝ} (q : I → E →ₗ[ℝ] ℝ)
    (inj : (∀ x, (∀ i, q i x = 0) → x = 0)) (unused : ¬ (∀ i, q i ≠ 0 → ∃ x, ∀ j, j ≠ i → |q j x| < |q i x|))
    (ih : ∀ (r : I → E →ₗ[ℝ] ℝ), (∀ x, (∀ i, r i x = 0) → x = 0) →
      (univ.filter fun k => r k ≠ 0).card < (univ.filter fun k => q k ≠ 0).card →
      ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧ (∀ j i, |r i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (r i (z j)) = c (r i (z k))) → j = k) :
    ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧ (∀ j i, |q i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k := by
  classical
  push Not at unused
  obtain ⟨i,hi,h⟩ := unused
  let r (k) : E →ₗ[ℝ] ℝ := if k = i then 0 else q k
  have eq (k) (hk : k ≠ i) : r k = q k := if_neg hk
  have joint (x) (hx : ∀ k, r k x = 0) : x = 0 := by
    refine inj x fun k => ?_
    by_cases hk : k = i
    · obtain ⟨j,hj,hj'⟩ := h x
      rw [← eq j hj,hx,abs_zero] at hj'
      rw [hk]
      exact abs_nonpos_iff.mp hj'
    rw [← eq k hk,hx]
  have lt : (univ.filter fun k => r k ≠ 0).card < (univ.filter fun k => q k ≠ 0).card := by
    apply card_lt_card
    simp only [ssubset_def]
    constructor
    · intro k hk
      obtain ⟨_,hne⟩ := mem_filter.mp hk
      have hh : k ≠ i := by rintro rfl; simp [r] at hne
      exact mem_filter.mpr ⟨mem_univ _,by rwa [← eq k hh]⟩
    intro sub
    have := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,hi⟩))).2
    simp [r] at this
  obtain ⟨A,inst,z,num,box,sep⟩ := ih r joint lt
  refine ⟨A,inst,z,num,?_,?_⟩
  · intro l k
    by_cases hk : k = i
    · obtain ⟨j,hj,hj'⟩ := h (z l)
      rw [hk]
      exact hj'.trans (by rw [← eq j hj];exact box _ _)
    rw [← eq k hk]
    exact box _ _
  intro l m he
  refine sep l m fun k => ?_
  unfold r
  split
  · rfl
  exact he k

theorem all_words (pivot : H1) (core : H2) [Nontrivial I]
    [FiniteDimensional ℝ E] (q : I → E →ₗ[ℝ] ℝ)
    (inj : (∀ x, (∀ i, q i x = 0) → x = 0)) :
    let c := fun r : ℝ => if |r| = 1 then r else 0
    ∃ (A : Type) (_ : Fintype A) (z : A → E),
      3 ^ finrank ℝ E ≤ Fintype.card A ∧ (∀ j i, |q i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k := by
  classical
  let c := fun r : ℝ => if |r| = 1 then r else 0
  have unit : ∀ t, |t| = 1 → c t = t := fun _ h => if_pos h
  have inside : ∀ t, |t| < 1 → c t = 0 := fun _ h => if_neg h.ne
  suffices step : ∀ m : ℕ, ∀ (D : Type) [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
      (q : I → D →ₗ[ℝ] ℝ), (∀ x, (∀ i, q i x = 0) → x = 0) →
      finrank ℝ D + (univ.filter fun k => q k ≠ 0).card ≤ m →
      ∃ (A : Type) (_ : Fintype A) (z : A → D),
      3 ^ finrank ℝ D ≤ Fintype.card A ∧ (∀ j i, |q i (z j)| ≤ 1) ∧
      ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k by
    exact step _ E q inj le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro D _ _ _ q joint measure
  by_cases active : (∀ i, q i ≠ 0 → ∃ x, ∀ j, j ≠ i → |q j x| < |q i x|)
  case neg =>
    apply remove_row q joint active
    intro r hr lt
    have hlt : finrank ℝ D + (univ.filter fun k => r k ≠ 0).card < m := by omega
    exact ih _ hlt D r hr le_rfl
  have smaller : ∀ (S : Submodule ℝ D), S < ⊤ →
      ∃ (A : Type) (_ : Fintype A) (z : A → D),
        3 ^ finrank ℝ S ≤ Fintype.card A ∧ (∀ j, z j ∈ S) ∧
        (∀ j i, |q i (z j)| ≤ 1) ∧
        ∀ j k, (∀ i, c (q i (z j)) = c (q i (z k))) → j = k := by
    intro S lt
    let r (i) := (q i).comp S.subtype
    have separate (x : S) (hx : ∀ i, r i x = 0) : x = 0 := Subtype.ext (joint x fun i => hx i)
    have sub : (univ.filter fun k => r k ≠ 0) ⊆ (univ.filter fun k => q k ≠ 0) := by
      intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,fun e => h (by simp [r,e])⟩
    have card := card_le_card sub
    have hd := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top] at hd
    have hlt : finrank ℝ S + (univ.filter fun k => r k ≠ 0).card < m := by omega
    obtain ⟨A,inst,z,num,box,sep⟩ := ih _ hlt S r separate le_rfl
    exact ⟨A,inst,fun j => (z j).val,num,fun j => (z j).property,box,sep⟩
  by_cases joined : (∀ U V : Submodule ℝ D, U < ⊤ → V < ⊤ → U ⊔ V = ⊤ →
      ∃ i, (∃ x ∈ U, q i x ≠ 0) ∧ ∃ y ∈ V, q i y ≠ 0)
  case neg => exact factors q joined smaller
  by_cases wide : (∀ x, x ≠ 0 → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      q i x ≠ 0 ∧ q j x ≠ 0 ∧ q k x ≠ 0)
  · exact core I D q wide active joined
  exact delete_pair unit inside pivot q joint wide smaller

lemma encode {x : ℝ} (h : |x| ≤ 1) :
    let k : Fin 3 := if x = 1 then 1 else if x = -1 then 2 else 0
    (if k = 1 then (1:ℝ) else if k = 2 then -1 else 0) = (if |x| = 1 then x else 0) ∧
    (k = 0 ↔ |x| < 1) := by
  by_cases e : x = 1
  · subst x
    norm_num
  by_cases e' : x = -1
  · subst x
    norm_num [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
  have lt := h.lt_of_ne (fun eq => ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp eq).elim e e')
  simp [lt,lt.ne,e,e',show (0 : Fin 3) ≠ 2 by decide]

/-- Every word realized in the section passes all the scalar tests.
The strict sum argument uses the parent reduction by Eloitor. -/
lemma tests [DecidableEq I] (x : I → ℝ) (box : ∀ i, |x i| ≤ 1) (g : Module.Dual ℝ (I → ℝ))
    (hx : g x = 0) :
    let w := fun i => if x i = 1 then (1:Fin 3) else if x i = -1 then 2 else 0
    let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
    g a = 0 ∨ |g a| < ∑ i, if w i = 0 then |g (Pi.single i 1)| else 0 := by
  intro w a
  let r (i) := g (Pi.single i 1)
  let d (i) := (a i - x i) * r i
  let m (i) := if w i = 0 then |r i| else 0
  have eq : g a = ∑ i, d i := by
    have e : a - x = ∑ i : I, (a i - x i) • (Pi.single i 1 : I → ℝ) := by
      ext k
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [← sub_zero (g a),← hx,← map_sub,e,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]
  have step (i) : d i = 0 ∨ |d i| < m i := by
    obtain ⟨hi,hi'⟩ := encode (box i)
    change a i = _ at hi
    change w i = 0 ↔ _ at hi'
    rcases (box i).eq_or_lt with he|hl
    · exact Or.inl (by simp [d,hi,he])
    by_cases hr : r i = 0
    · exact Or.inl (by simp [d,hr])
    right
    simp only [d,m,if_pos (hi'.mpr hl),hi,if_neg hl.ne,zero_sub,abs_mul,abs_neg]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hl (abs_pos.mpr hr)
  change g a = 0 ∨ |g a| < ∑ i, m i
  rw [eq]
  by_cases h : ∀ i, d i = 0
  · simp [h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  right
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (sum_lt_sum ?_ ?_)
  · intro i _
    rcases step i with hz|hlt
    · rw [hz,abs_zero]
      unfold m
      split <;> simp
    exact hlt.le
  exact ⟨j,mem_univ _,(step j).resolve_left hj⟩

theorem sharp (pivot : H1) (core : H2) [Nontrivial I] [DecidableEq I]
    (M : Submodule ℝ (Module.Dual ℝ (I → ℝ))) (C : Finset (Module.Dual ℝ (I → ℝ)))
    (incl : ∀ g ∈ C, g ∈ M) :
    3 ^ (Fintype.card I - finrank ℝ M) ≤
      {w : I → Fin 3 | ∀ g ∈ C,
        let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
        g a = 0 ∨ |g a| < ∑ i, if w i = 0 then |g (Pi.single i 1)| else 0}.ncard := by
  let V := M.dualCoannihilator
  let q (i : I) := (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp V.subtype
  have hd : finrank ℝ M + finrank ℝ V = Fintype.card I :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq M).trans (finrank_pi ℝ)
  obtain ⟨A,inst,z,num,box,sep⟩ := all_words pivot core q
    (fun x hx => Subtype.ext (funext fun i => hx i))
  let w (a : A) (i : I) := if q i (z a) = 1 then (1:Fin 3) else if q i (z a) = -1 then 2 else 0
  have inj : Function.Injective w := by
    intro a b e
    apply sep
    intro i
    have v (l) : (if w l i = 1 then (1:ℝ) else if w l i = 2 then -1 else 0) =
        if |q i (z l)| = 1 then q i (z l) else 0 := (encode (box l i)).1
    dsimp only
    rw [← v a,← v b,e]
  have count : (Set.range w).ncard = Fintype.card A := by
    rw [← Set.image_univ,inj.injOn.ncard_image,Set.ncard_univ,Nat.card_eq_fintype_card]
  rw [show Fintype.card I - finrank ℝ M = finrank ℝ V by omega]
  refine num.trans (count.symm.le.trans (Set.ncard_le_ncard ?_))
  rintro _ ⟨j,rfl⟩ g hg
  exact tests (z j).val (box j) g ((Submodule.mem_dualCoannihilator _).mp (z j).property g (incl _ hg))

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2.H2 := by
  intro pivot core I _ _ M C incl _ _ dim _
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (sharp pivot core M C incl).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1

