import OMAReductions.R_wp_orchard_planting_problem_R1

/-!
# A cyclic orchard with exactly n(n−3)/6+1 three-point lines
Credit: @Oceanswave

Take the cotangents of the half-shifted angles (j+1/2)π/n. On the rational
graph y=(Ax+B)/(1+x²), the collinearity determinant factors into a Vandermonde
factor and the sine of the sum of three angles minus their common phase.
Thus distinct triples are collinear exactly when their labels sum to zero.
Count the ordered pairs with a distinct third label. Each unordered triple
gives six pairs, and the two repeated-label cases each omit precisely the
3-torsion. Bounding its size between one and three settles the integer rounding.
The construction uses an affine chart with no parameter at infinity, including
when 3 divides n. Compare Green and Tao, Proposition 2.6, arXiv:1208.4714.
-/


namespace OrchardCyclic
open Finset

private def triples (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  (univ.powersetCard 3).filter fun T => T.sum id = 0
private def other {n : ℕ} (a b : ZMod n) := -(a+b)

private lemma ordered_count (n : ℕ) [NeZero n] :
    6 * (triples n).card =
    ((univ : Finset (ZMod n)).offDiag.filter (fun q => other q.1 q.2 ≠ q.1 ∧ other q.1 q.2 ≠ q.2)).card := by
  classical
  let domain := (triples n).sigma fun T => T.offDiag
  have domainCard : domain.card = 6*(triples n).card := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _T ∈ triples n, 6 := by
        apply sum_congr rfl
        intro T hT
        have h := (mem_powersetCard.mp (mem_filter.mp hT).1).2
        simp [offDiag_card,h]
      _ = _ := by simp [mul_comm]
  rw [← domainCard]
  apply Finset.card_bij (fun x _ => x.2)
  · rintro ⟨T,a,b⟩ hx
    obtain ⟨hT,hab⟩ := mem_sigma.mp hx
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    obtain ⟨hs,hzero⟩ := mem_filter.mp hT
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
    simp [hxy,hxz,hyz] at hzero
    simp only [mem_insert,mem_singleton] at ha hb
    simp only [mem_filter,mem_offDiag,mem_univ,true_and]
    refine ⟨hne,?_⟩
    rcases ha with h|h|h <;> rcases hb with h'|h'|h' <;> subst_vars <;>
      simp_all [other] <;> grind only [= neg_add_rev]
  · rintro ⟨T,a,b⟩ ht ⟨U,c,d⟩ hu eq
    change (a,b)=(c,d) at eq
    cases eq
    have canon (V : Finset (ZMod n)) (h : Sigma.mk V (a,b) ∈ domain) : V = {a,b,other a b} := by
      obtain ⟨hV,hab⟩ := mem_sigma.mp h
      obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
      obtain ⟨hs,hzero⟩ := mem_filter.mp hV
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
      simp [hxy,hxz,hyz] at hzero
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with h|h|h <;> rcases hb with h'|h'|h' <;> subst_vars <;>
        simp_all [other] <;> ext v <;> simp <;> grind only [= neg_add_rev]
    rw [canon T ht,canon U hu]
  · rintro ⟨a,b⟩ h
    obtain ⟨hab,hc⟩ := mem_filter.mp h
    have ne := (mem_offDiag.mp hab).2.2
    change a ≠ b at ne
    change other a b ≠ a ∧ other a b ≠ b at hc
    let T : Finset (ZMod n) := {a,b,other a b}
    refine ⟨⟨T,(a,b)⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,
      mem_offDiag.mpr ⟨by simp [T],by simp [T],ne⟩⟩,rfl⟩
    · simp [T,ne,hc.1.symm,hc.2.symm]
    · simp [T,ne,hc.1.symm,hc.2.symm]
      unfold other; abel

private lemma cyclicCount (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (triples n).card = n*(n-3)/6+1 := by
  classical
  let tors := (univ : Finset (ZMod n)).filter fun a => a+a+a=0
  let regular := (univ : Finset (ZMod n)).filter fun a => ¬a+a+a=0
  have split : tors.card + regular.card = n := by
    simpa [tors,regular] using ((univ : Finset (ZMod n)).card_filter_add_card_filter_not (fun a => a+a+a=0))
  have low : 1 ≤ tors.card := card_pos.mpr ⟨0,by simp [tors]⟩
  have mulEq (x : ZMod n) (hx : x ∈ tors) : (3*x.val)/n*n = 3*x.val := by
    apply Nat.div_mul_cancel
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h := (mem_filter.mp hx).2
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination h
  have high : tors.card ≤ 3 := by
    apply (show (univ : Finset (Fin 3)).card = 3 by simp) ▸
      (Finset.card_le_card_of_injOn (fun x : ZMod n => (⟨(3*x.val)/n,by
        apply (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
        have := x.val_lt; omega⟩ : Fin 3)) (fun _ _ => mem_univ _) ?_)
    intro a ha b hb eq
    have e := congrArg Fin.val eq
    dsimp at e
    apply ZMod.val_injective
    have va := mulEq a ha
    have vb := mulEq b hb
    rw [e] at va
    omega
  let allPairs := (univ : Finset (ZMod n)).offDiag
  let good := allPairs.filter fun q => other q.1 q.2 ≠ q.1 ∧ other q.1 q.2 ≠ q.2
  let bad := allPairs.filter fun q => ¬(other q.1 q.2 ≠ q.1 ∧ other q.1 q.2 ≠ q.2)
  let left := regular.image fun a => (a,-(a+a))
  let right := regular.image fun a => (-(a+a),a)
  have excluded : bad = left ∪ right := by
    apply Finset.ext
    rintro ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨pair,h⟩ := mem_filter.mp h
      have ne : a ≠ b := (mem_offDiag.mp pair).2.2
      change ¬ (-(a+b) ≠ a ∧ -(a+b) ≠ b) at h
      apply mem_union.mpr
      by_cases ha : -(a+b) = a
      · left
        apply mem_image.mpr
        refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext rfl ?_⟩
        · intro zero; apply ne; linear_combination ha + zero
        · change -(a+a)=b; linear_combination ha
      · have hb : -(a+b) = b := by grind
        right
        apply mem_image.mpr
        refine ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext ?_ rfl⟩
        · intro zero; apply ne; linear_combination -hb - zero
        · change -(b+b)=a; linear_combination hb
    · intro h
      rcases mem_union.mp h with ha|hb
      · obtain ⟨x,hx,eq⟩ := mem_image.mp ha
        have reg := (mem_filter.mp hx).2
        cases eq
        apply mem_filter.mpr
        exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by dsimp; grind⟩,by dsimp [other]; grind⟩
      · obtain ⟨x,hx,eq⟩ := mem_image.mp hb
        have reg := (mem_filter.mp hx).2
        cases eq
        apply mem_filter.mpr
        exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by dsimp; grind⟩,by dsimp [other]; grind⟩
  have disj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,eq⟩ := mem_image.mp hy
    have aa := congrArg Prod.fst eq
    have bb := congrArg Prod.snd eq
    dsimp at aa bb
    have h := (mem_filter.mp ha).2
    grind
  have lc : left.card = regular.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have rc : right.card = regular.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have total : good.card + bad.card = allPairs.card := allPairs.card_filter_add_card_filter_not _
  rw [excluded,card_union_of_disjoint disj,lc,rc] at total
  have oc : good.card = 6*(triples n).card := (ordered_count n).symm
  have ap : allPairs.card = n*n-n := by simp [allPairs,offDiag_card]
  have sub : n*(n-3) = n*n-3*n := by rw [Nat.mul_sub, Nat.mul_comm n 3]
  have nn : 3*n ≤ n*n := Nat.mul_le_mul_right n hn
  omega

open Set Real
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def pt (t y : ℝ) : Plane := WithLp.toLp 2 ![t,y]
private lemma detCriterion (a b c u v w : ℝ) (hab : a ≠ b) :
    Collinear ℝ ({pt c w,pt a u,pt b v} : Set Plane) ↔
      (c-a)*(v-u) = (w-u)*(b-a) := by
  have different : pt a u ≠ pt b v := fun eq => hab (congrArg (fun X : Plane => X 0) eq)
  constructor
  · intro h
    obtain ⟨r,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (h.mem_affineSpan_of_mem_of_ne (by simp : pt a u ∈ _) (by simp : pt b v ∈ _) (by simp : pt c w ∈ _) different)
    have ex := congrArg (fun X : Plane => X 0) eq
    have ey := congrArg (fun X : Plane => X 1) eq
    simp [AffineMap.lineMap_apply_module,pt] at ex ey
    rw [← ex,← ey]
    ring 
  · intro h
    apply collinear_insert_of_mem_affineSpan_pair
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(c-a)/(b-a),?_⟩
    have hba := sub_ne_zero.mpr hab.symm
    ext j
    fin_cases j <;> simp [AffineMap.lineMap_apply_module,pt] <;> field_simp <;> linarith

private noncomputable def height (A B t : ℝ) := (A*t+B)/(1+t^2)
private lemma cubic (A B a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Collinear ℝ ({pt c (height A B c),pt a (height A B a),pt b (height A B b)} : Set Plane) ↔
    A*(a*b*c-a-b-c)+B*(a*b+a*c+b*c-1)=0 := by
  rw [detCriterion _ _ _ _ _ _ hab]
  unfold height
  have ha : 1+a^2 ≠ 0 := by positivity
  have hb : 1+b^2 ≠ 0 := by positivity
  have hc : 1+c^2 ≠ 0 := by positivity
  field_simp
  rw [← sub_eq_zero]
  have factor : (a-b)*(a-c)*(b-c) ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc)
  constructor
  · intro h
    have res := (mul_eq_zero.mp (show (a-b)*(a-c)*(b-c)*(A*(a*b*c-a-b-c)+B*(a*b+a*c+b*c-1))=0 by linear_combination h)).resolve_left factor
    linear_combination res
  · intro h
    linear_combination ((a-b)*(a-c)*(b-c))*h

private noncomputable def angle {n : ℕ} (i : ZMod n) : ℝ := (i.val + 1/2) * π / n
private noncomputable def phase (n : ℕ) : ℝ := (3/2)*π/n
private noncomputable def parameter {n : ℕ} (i : ZMod n) := cos (angle i) / sin (angle i)

private lemma angle_bounds {n : ℕ} [NeZero n] (i : ZMod n) : angle i ∈ Ioo 0 π := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.val_lt
  refine ⟨by unfold angle; positivity, (div_lt_iff₀ hn).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hi pi_pos.le,pi_pos]

private lemma parameter_inj {n : ℕ} [NeZero n] : Function.Injective (parameter (n:=n)) := by
  intro i j eq
  obtain ⟨hi,hi'⟩ := angle_bounds i
  obtain ⟨hj,hj'⟩ := angle_bounds j
  have si := sin_pos_of_pos_of_lt_pi hi hi'
  have sj := sin_pos_of_pos_of_lt_pi hj hj'
  have cross := (div_eq_div_iff si.ne' sj.ne').mp eq
  have e : sin (angle i - angle j) = 0 := by rw [sin_sub]; linarith
  have h := (sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < angle i-angle j) (by linarith : angle i-angle j<π)).mp e
  have same : angle i = angle j := sub_eq_zero.mp h
  unfold angle at same
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp at same
  have ev : (i.val:ℝ)=j.val := by nlinarith [pi_pos]
  exact ZMod.val_injective n (by exact_mod_cast ev)

private lemma angle_sum {n : ℕ} [NeZero n] (a b c : ZMod n) :
    sin (angle a+angle b+angle c-phase n)=0 ↔ a+b+c=0 := by
  let s : ℤ := (a.val:ℤ)+b.val+c.val
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have es : angle a+angle b+angle c-phase n = (s:ℝ)*π/n := by
    simp [angle,phase,s]; ring
  rw [es,sin_eq_zero_iff]
  have cast : (s : ZMod n) = a+b+c := by simp [s]
  rw [← cast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    have e : (s:ℝ) = n*(k:ℝ) := by
      have e := (eq_div_iff hn).mp h
      apply (mul_left_inj' pi_pos.ne').mp
      linear_combination -e
    exact_mod_cast e
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    have e : (s:ℝ) = n*(k:ℝ) := by exact_mod_cast h
    rw [e]
    field_simp

private lemma sineIdentity (x y z φ : ℝ) (hx : sin x ≠ 0) (hy : sin y ≠ 0) (hz : sin z ≠ 0) :
    let a := cos x / sin x
    let b := cos y / sin y
    let c := cos z / sin z
    (-sin φ)*(a*b*c-a-b-c)+cos φ*(a*b+a*c+b*c-1) = 0 ↔ sin (x+y+z-φ)=0 := by
  dsimp only
  field_simp
  simp only [sin_sub,sin_add,cos_add]
  constructor <;> intro h <;> linear_combination h

private noncomputable def tree {n : ℕ} (a : ZMod n) : Plane :=
  pt (parameter a) (height (-sin (phase n)) (cos (phase n)) (parameter a))

private lemma tree_inj {n : ℕ} [NeZero n] : Function.Injective (tree (n:=n)) := by
  intro a b h
  apply parameter_inj
  exact congrArg (fun X : Plane => X 0) h

private lemma law {n : ℕ} [NeZero n] {a b c : ZMod n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Collinear ℝ ({tree a,tree b,tree c} : Set Plane) ↔ a+b+c=0 := by
  have nz (i : ZMod n) : sin (angle i) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (angle_bounds i).1 (angle_bounds i).2).ne'
  change Collinear ℝ ({pt _ _,pt _ _,pt _ _} : Set Plane) ↔ _
  rw [cubic _ _ _ _ _ (parameter_inj.ne bc) (parameter_inj.ne ab.symm) (parameter_inj.ne ac.symm)]
  have h := sineIdentity (angle b) (angle c) (angle a) (phase n) (nz b) (nz c) (nz a)
  dsimp only at h
  unfold parameter
  rw [h,angle_sum]
  abel_nf

private lemma plant (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∃ P : Finset Plane, P.card=n ∧ OMA.S_wp_orchard_planting_problem.threePointLines P=n*(n-3)/6+1 := by
  classical
  let e : ZMod n ↪ Plane := ⟨tree,tree_inj⟩
  let P := (univ : Finset (ZMod n)).map e
  have label {x : Plane} (hx : x ∈ P) : ∃ a : ZMod n, tree a = x := by
    obtain ⟨a,_,he⟩ := mem_map.mp hx
    exact ⟨a,he⟩
  let lines : Set (Finset Plane) := {T | T ⊆ P ∧ T.card=3 ∧ Collinear ℝ (T : Set Plane) ∧
    ∀ x ∈ P, Collinear ℝ (insert x (T : Set Plane)) → x ∈ T}
  have equality : lines = (↑((triples n).image (Finset.map e)) : Set (Finset Plane)) := by
    ext1 T
    constructor
    · rintro ⟨sub,hcard,col,_⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hcard
      obtain ⟨a,rfl⟩ := label (sub (mem_insert_self _ _))
      obtain ⟨b,rfl⟩ := label (sub (by simp : y ∈ _))
      obtain ⟨c,rfl⟩ := label (sub (by simp : z ∈ _))
      have ab : a ≠ b := fun he => hxy (congrArg tree he)
      have ac : a ≠ c := fun he => hxz (congrArg tree he)
      have bc : b ≠ c := fun he => hyz (congrArg tree he)
      have zero := (law ab ac bc).mp (by simpa using col)
      apply mem_image.mpr
      refine ⟨{a,b,c},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [ab,ac,bc]⟩,?_⟩,?_⟩
      · simpa [ab,ac,bc,add_assoc] using zero
      · simp [e]
    · intro hx
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨hps,hsum⟩ := mem_filter.mp hs
      obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hps).2
      have zero : a+b+c=0 := by simpa [ab,ac,bc,add_assoc] using hsum
      have col := (law ab ac bc).mpr zero
      refine ⟨Finset.map_subset_map.mpr (subset_univ _),by simp [ab,ac,bc],by simpa [e] using col,?_⟩
      intro x hx hc
      obtain ⟨d,rfl⟩ := label hx
      by_contra h
      have da : d ≠ a := by intro eq; subst d; simp [e] at h
      have db : d ≠ b := by intro eq; subst d; simp [e] at h
      have dc : d ≠ c := by intro eq; subst d; simp [e] at h
      have sub : ({tree d,tree a,tree b} : Set Plane) ⊆
          insert (tree d) ((({a,b,c} : Finset (ZMod n)).map e : Finset Plane) : Set Plane) := by
        simp [e]
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
        tauto
      have zero' := (law da db ab).mp (hc.subset sub)
      exact dc (by linear_combination zero' - zero)
  refine ⟨P,by simp [P],?_⟩
  change lines.ncard = _
  rw [equality,Set.ncard_coe_finset,Finset.card_image_of_injective _ (Finset.map_injective e)]
  exact cyclicCount n hn

end OrchardCyclic

theorem OMA.solution : OMA.R_wp_orchard_planting_problem_R1.H1 := by
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  exact OrchardCyclic.plant n hn
