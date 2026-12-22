import OMAStatements.S_oeis_a051602

-- Credit: @yuka30240
-- The stability question is related to Kurz, arXiv:2112.12716v2,
-- Conjecture 45. Only one fixed coarse relative scale is used here.
-- The last two questions concern finite local tests on the disk.
namespace OMA.R_oeis_a051602_R2
open Classical OMA.S_oeis_a051602 Finset Module

/-- Coarse stability on the integer grid. Outside a sparse set of sizes,
some lattice maximizer has at most n / 65536 points outside an n-point
disk. This hypothesis does not require any disk to be optimal. -/
def H1 : Prop :=
  Filter.Tendsto (fun N : ℕ => (((range N).filter fun n =>
    ¬ ∃ S T : Finset (ℝ × ℝ), S.card = n ∧ IsCircleGrid S ∧ T.card = n ∧
      (∀ p ∈ T, ∃ i j : ℤ, p = ((i:ℝ),(j:ℝ))) ∧ 65536*(T \ S).card ≤ n ∧
      ∀ U : Finset (ℝ × ℝ), U.card = n →
        (∀ p ∈ U, ∃ i j : ℤ, p = ((i:ℝ),(j:ℝ))) → numSquares U ≤ numSquares T).card : ℝ) / N)
    Filter.atTop (nhds 0)

/-- Single exchanges. Count sizes at which replacing one disk point by a
parallelogram completion of surviving points beats the entire disk family.
For a fixed disk, only triples of surviving points need be considered. -/
def H2 : Prop :=
  Filter.Tendsto (fun N : ℕ => (((range N).filter fun n =>
    ∃ S T : Finset (ℝ × ℝ), S.card = n ∧ IsCircleGrid S ∧ T.card = n ∧ (T \ S).card = 1 ∧
      (∀ x ∈ T \ S, ∃ a ∈ S ∩ T, ∃ b ∈ S ∩ T, ∃ c ∈ S ∩ T, x = a + b - c) ∧
      ∀ D : Finset (ℝ × ℝ), D.card = n → IsCircleGrid D → numSquares D < numSquares T).card : ℝ) / N)
    Filter.atTop (nhds 0)

/-- Multiple exchanges. Test only replacements from the same finite
list, requiring at least six times the exchange size in completions per
new point on the common part. Every one-step return towards the disk
must already lose the strict advantage over the disk family. -/
def H3 : Prop :=
  Filter.Tendsto (fun N : ℕ => (((range N).filter fun n =>
    ∃ S T : Finset (ℝ × ℝ), S.card = n ∧ IsCircleGrid S ∧ T.card = n ∧
      2 ≤ (T \ S).card ∧ 65536*(T \ S).card ≤ n ∧
      (∀ x ∈ T \ S, ∃ a ∈ S ∩ T, ∃ b ∈ S ∩ T, ∃ c ∈ S ∩ T, x = a + b - c) ∧
      (∀ x ∈ T \ S, 6*(T \ S).card ≤
        ((insert x (S ∩ T)).powerset.filter fun Q => IsSquare Q ∧ x ∈ Q).card) ∧
      (∀ x ∈ T \ S, ∀ y ∈ S \ T, ∃ D : Finset (ℝ × ℝ), D.card = n ∧
        IsCircleGrid D ∧ numSquares (insert y (T.erase x)) ≤ numSquares D) ∧
      ∀ D : Finset (ℝ × ℝ), D.card = n → IsCircleGrid D → numSquares D < numSquares T).card : ℝ) / N)
    Filter.atTop (nhds 0)

/-- Choose any specified vertex as the start of a counterclockwise tour. -/
lemma corner {Q : Finset (ℝ × ℝ)} (h : IsSquare Q) {p : ℝ × ℝ} (hp : p ∈ Q) :
    ∃ a b : ℝ, Q = {p, (p.1+a,p.2+b), (p.1+a-b,p.2+b+a), (p.1-b,p.2+a)} := by
  obtain ⟨⟨x,y⟩, ⟨u,v⟩, _, rfl⟩ := h
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨-v-u,u-v,?_⟩
    ext z
    simp only [mem_insert, mem_singleton]
    ring_nf
  · refine ⟨v-u,-v-u,?_⟩
    ext z
    simp only [mem_insert, mem_singleton]
    ring_nf
    tauto
  · refine ⟨u+v,v-u,?_⟩
    ext z
    simp only [mem_insert, mem_singleton]
    ring_nf
    tauto
  · refine ⟨u-v,u+v,?_⟩
    ext z
    simp only [mem_insert, mem_singleton]
    ring_nf
    tauto

/-- Given two distinct vertices, the second is either the successor,
the predecessor, or the opposite vertex. Each choice fixes the square. -/
lemma codegree (T : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) (hpq : p ≠ q) :
    (T.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q ∧ q ∈ Q).card ≤ 3 := by
  let x := q.1-p.1
  let y := q.2-p.2
  let A : Finset (ℝ × ℝ) := {(x,y),(y,-x),((x+y)/2,(y-x)/2)}
  let F (v : ℝ × ℝ) : Finset (ℝ × ℝ) :=
    {p, (p.1+v.1,p.2+v.2), (p.1+v.1-v.2,p.2+v.2+v.1), (p.1-v.2,p.2+v.1)}
  have hA : A.card ≤ 3 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (card_insert_le _ _).trans (by simp)
  refine le_trans (card_le_card ?_) (card_image_le (f := F) |>.trans hA)
  intro Q hQ
  obtain ⟨-, hs, hp, hq⟩ := mem_filter.mp hQ
  obtain ⟨a,b,rfl⟩ := corner hs hp
  refine mem_image.mpr ⟨(a,b), ?_, rfl⟩
  simp only [mem_insert, mem_singleton] at hq
  simp only [A, mem_insert, mem_singleton, Prod.mk.injEq, x, y]
  rcases hq with h|h|h|h
  · exact False.elim (hpq h.symm)
  · left
    rw [h]
    constructor <;> dsimp <;> ring
  · right; right
    rw [h]
    constructor <;> dsimp <;> ring
  · right; left
    rw [h]
    constructor <;> dsimp <;> ring

lemma square_card_le {Q : Finset (ℝ × ℝ)} (h : IsSquare Q) : Q.card ≤ 4 := by
  obtain ⟨_,_,_,rfl⟩ := h
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_insert_le _ _).trans (by simp)

/-- Split the score into the part surviving deletion and the part lost. -/
lemma erase_score (S : Finset (ℝ × ℝ)) (p : ℝ × ℝ) :
    numSquares S = numSquares (S.erase p) +
      (S.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q).card := by
  let A := S.powerset.filter IsSquare
  have h : (A.filter fun Q => p ∉ Q) = (S.erase p).powerset.filter IsSquare := by
    ext Q
    simp only [A, mem_filter, mem_powerset, subset_erase]
    tauto
  have e : (A.filter fun Q => p ∈ Q) = (S.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q) := by
    ext Q
    simp only [A, mem_filter]
    tauto
  have z := card_filter_add_card_filter_not (s := A) (fun Q => p ∈ Q)
  rw [e,h,add_comm] at z
  exact z.symm

/-- Keeping all of B and p loses at most three squares through p per
discarded vertex, even when p did not originally belong to B. -/
lemma thinning (S B : Finset (ℝ × ℝ)) (p : ℝ × ℝ) :
    (S.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q).card ≤
      ((insert p B).powerset.filter fun Q => IsSquare Q ∧ p ∈ Q).card +
        3 * (S \ B).card := by
  let I := (S \ B).erase p
  let C (q : ℝ × ℝ) := S.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q ∧ q ∈ Q
  have bound : (I.biUnion C).card ≤ 3 * (S \ B).card := by
    refine card_biUnion_le.trans ?_
    calc
      ∑ q ∈ I, (C q).card ≤ ∑ _q ∈ I, 3 :=
        sum_le_sum fun q hq => codegree S p q (mem_erase.mp hq).1.symm
      _ = 3 * I.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left bound _))
  intro Q hQ
  obtain ⟨hsub,hs,hp⟩ := mem_filter.mp hQ
  by_cases h : Q ⊆ insert p B
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr h,hs,hp⟩)
  obtain ⟨q,hq,hout⟩ := not_subset.mp h
  rw [mem_insert,not_or] at hout
  have hi : q ∈ I := mem_erase.mpr ⟨hout.1,mem_sdiff.mpr ⟨mem_powerset.mp hsub hq,hout.2⟩⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨q,hi,mem_filter.mpr ⟨hsub,hs,hp,hq⟩⟩)

private lemma project_box (c R : ℝ) (k : ℕ) (hr : R < 8 * (k+1 : ℝ)) (hR : 0 ≤ R)
    (x : ℤ) (h : ((x : ℝ)-c)^2 ≤ R^2) :
    x ∈ Icc (⌊c⌋-8*(k+1 : ℤ)) (⌊c⌋+8*(k+1 : ℤ)) := by
  have hx : -R ≤ (x : ℝ)-c ∧ (x : ℝ)-c ≤ R := by
    rw [← abs_le]
    exact (sq_le_sq₀ (abs_nonneg _) hR).mp (by rwa [sq_abs])
  apply mem_Icc.mpr
  constructor
  · have v : (⌊c⌋ : ℝ)-8*(k+1 : ℝ) ≤ x := by linarith [Int.floor_le c]
    exact_mod_cast v
  · have v : (x : ℝ) < (⌊c⌋ : ℝ)+8*(k+1 : ℝ) + 1 := by linarith [Int.lt_floor_add_one c]
    have w : x < ⌊c⌋+8*(k+1 : ℤ)+1 := by exact_mod_cast v
    omega

/-- An enclosing box used only to choose a scale for the central grid. -/
lemma disk_box (S : Finset (ℝ × ℝ)) (c : ℝ × ℝ) (R : ℝ) (k : ℕ)
    (hr : R < 8 * (k+1 : ℝ)) (hR : 0 ≤ R)
    (h : ∀ p ∈ S, ∃ x y : ℤ, p = ((x:ℝ),(y:ℝ)) ∧ (p.1-c.1)^2+(p.2-c.2)^2 ≤ R^2) :
    S.card ≤ (16*(k+1)+1)^2 := by
  let I (z : ℝ) := Icc (⌊z⌋-8*(k+1 : ℤ)) (⌊z⌋+8*(k+1 : ℤ))
  let B (z : ℝ) := (I z).image (Int.cast : ℤ → ℝ)
  have hB (z) : (B z).card ≤ 16*(k+1)+1 := by
    apply card_image_le.trans
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have sub : S ⊆ B c.1 ×ˢ B c.2 := by
    intro p hp
    obtain ⟨x,y,rfl,he⟩ := h p hp
    dsimp only at he
    apply mem_product.mpr
    constructor
    · exact mem_image_of_mem _ (project_box _ R k hr hR x (by nlinarith [sq_nonneg ((y:ℝ)-c.2)]))
    · exact mem_image_of_mem _ (project_box _ R k hr hR y (by nlinarith [sq_nonneg ((x:ℝ)-c.1)]))
  apply (card_le_card sub).trans
  rw [card_product, pow_two]
  exact Nat.mul_le_mul (hB _) (hB _)

/-- Both remaining vertices stay inside when one end of the diagonal
is in the disk and the other has squared distance at most R^2 / 8. -/
lemma central_diagonal (x y u v R : ℝ) (h : x^2+y^2 ≤ R^2)
    (hc : 8*(u^2+v^2) ≤ R^2) :
    ((x+y+u-v)/2)^2 + ((y-x+u+v)/2)^2 ≤ R^2 ∧
    ((x-y+u+v)/2)^2 + ((x+y-u+v)/2)^2 ≤ R^2 := by
  constructor
  · nlinarith only [h,hc,sq_nonneg (x+y-2*(u-v)),sq_nonneg (y-x-2*(u+v)),sq_nonneg R]
  · nlinarith only [h,hc,sq_nonneg (x-y-2*(u+v)),sq_nonneg (x+y-2*(v-u)),sq_nonneg R]

/-- Use a subgrid of spacing two to ensure integral completions. -/
lemma central_coord (z c R : ℝ) (k j : ℕ) (hk : 1 ≤ k)
    (hr : 8 * (k:ℝ) ≤ R) (hj : j < k) :
    (z + 2*((⌊(c-z)/2⌋ : ℝ)+j) - c)^2 ≤ (R/4)^2 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (j:ℝ) < k := by exact_mod_cast hj
  have h3 : (0:ℝ) ≤ j := by positivity
  apply (sq_le_sq₀ (by positivity : (0:ℝ) ≤ |z + 2*((⌊(c-z)/2⌋ : ℝ)+j) - c|)
    (by linarith : (0:ℝ) ≤ R/4)).mpr ?_ |>.trans' (le_of_eq (sq_abs _).symm)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((c-z)/2),Int.lt_floor_add_one ((c-z)/2)]

lemma internal_square (S : Finset (ℝ × ℝ)) (c : ℝ × ℝ) (R : ℝ)
    (hg : ∀ p, p ∈ S ↔ ∃ x y : ℤ, p = ((x:ℝ),(y:ℝ)) ∧ (p.1-c.1)^2+(p.2-c.2)^2 ≤ R^2)
    (p : ℝ × ℝ) (hp : p ∈ S) (a b : ℤ)
    (hc : 8*((p.1+2*a-c.1)^2+(p.2+2*b-c.2)^2) ≤ R^2)
    (hne : (p.1+2*a,p.2+2*b) ≠ p) :
    ∃ Q ∈ S.powerset.filter (fun Q => IsSquare Q ∧ p ∈ Q),
      (p.1+2*a,p.2+2*b) ∈ Q := by
  obtain ⟨x,y,he,hd⟩ := (hg p).mp hp
  have hh := central_diagonal (p.1-c.1) (p.2-c.2) (p.1+2*a-c.1) (p.2+2*b-c.2) R hd hc
  let B : ℝ × ℝ := (p.1+a-b,p.2+b+a)
  let D : ℝ × ℝ := (p.1+a+b,p.2+b-a)
  let U : ℝ × ℝ := (p.1+2*a,p.2+2*b)
  have hB : B ∈ S := by
    refine (hg B).mpr ⟨x+a-b,y+b+a,?_,?_⟩
    · simp [B,he]
    · dsimp only [B]
      linarith only [hh.1]
  have hD : D ∈ S := by
    refine (hg D).mpr ⟨x+a+b,y+b-a,?_,?_⟩
    · simp [D,he]
    · dsimp only [D]
      linarith only [hh.2]
  have hU : U ∈ S := by
    refine (hg U).mpr ⟨x+2*a,y+2*b,?_,?_⟩
    · simp [U,he]
    · dsimp only [U]
      nlinarith only [hc,sq_nonneg R]
  have hs : IsSquare {p,D,U,B} := by
    refine ⟨(p.1+a,p.2+b), (-(a:ℝ),-(b:ℝ)), ?_, ?_⟩
    · intro eq
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
      apply hne
      apply Prod.ext <;> dsimp <;> linarith
    · dsimp only [B,D,U]
      rw [show (p.1+(a:ℝ)+ -a,p.2+(b:ℝ)+ -b) = p from
        Prod.ext (by dsimp; ring) (by dsimp; ring)]
      ring_nf
  refine ⟨{p,D,U,B},mem_filter.mpr ⟨mem_powerset.mpr ?_,hs,by simp⟩,?_⟩
  · simp [insert_subset_iff, hp,hD,hU,hB]
  · simp [U]

/-- All vertices of a sufficiently large lattice disk have linear
square degree. The slack in the constants avoids any discrepancy estimate. -/
lemma disk_degree (S : Finset (ℝ × ℝ)) (hg : IsCircleGrid S)
    (p : ℝ × ℝ) (hp : p ∈ S) (m : ℕ) (hm : 65536*m ≤ S.card) :
    12*m ≤ (S.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q).card := by
  by_cases hm0 : m = 0
  · simp [hm0]
  obtain ⟨c,r,h⟩ := hg
  let R := |r|
  let k := ⌊R/8⌋₊
  have hR : 0 ≤ R := abs_nonneg _
  have hs : ∀ p, p ∈ S ↔ ∃ x y : ℤ, p = ((x:ℝ),(y:ℝ)) ∧
      (p.1-c.1)^2+(p.2-c.2)^2 ≤ R^2 := by simpa only [R,sq_abs] using h
  have hl : 8*(k:ℝ) ≤ R := by
    have hf : (k:ℝ) ≤ R/8 := Nat.floor_le (by positivity)
    linarith
  have hu : R < 8*((k:ℝ)+1) := by
    have hf : R/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have box := disk_box S c R k hu hR (fun z hz => (hs z).mp hz)
  have hk : 1 ≤ k := by
    by_contra! hk
    rw [show k = 0 by omega] at box
    norm_num at box
    omega
  have hscale : 49*m ≤ k^2 := by
    have hl' := Nat.pow_le_pow_left (show 16*(k+1)+1 ≤ 34*k by omega) 2
    rw [mul_pow] at hl'
    omega
  let A := S.powerset.filter fun Q => IsSquare Q ∧ p ∈ Q
  let ax (i : ℕ) : ℤ := ⌊(c.1-p.1)/2⌋ + i
  let ay (j : ℕ) : ℤ := ⌊(c.2-p.2)/2⌋ + j
  let G (t : ℕ × ℕ) : ℝ × ℝ := (p.1+2*(ax t.1:ℝ),p.2+2*(ay t.2:ℝ))
  have hi : Function.Injective G := by
    rintro ⟨i,j⟩ ⟨u,v⟩ hsame
    obtain ⟨hx,hy⟩ := Prod.mk.inj hsame
    simp only [ax,ay,Int.cast_add,Int.cast_natCast] at hx hy
    have he : (i:ℝ) = u := by linarith
    have hf : (j:ℝ) = v := by linarith
    exact Prod.ext (by dsimp; exact_mod_cast he) (by dsimp; exact_mod_cast hf)
  have hcard : (range k ×ˢ range k).card ≤ (insert p (A.biUnion id)).card := by
    refine card_le_card_of_injOn G ?_ hi.injOn
    rintro ⟨i,j⟩ hij
    obtain ⟨h₁,h₂⟩ := mem_product.mp hij
    have hx := central_coord p.1 c.1 R k i hk hl (mem_range.mp h₁)
    have hy := central_coord p.2 c.2 R k j hk hl (mem_range.mp h₂)
    by_cases hne : G (i,j) = p
    · exact mem_insert.mpr (Or.inl hne)
    have hc : 8*((p.1+2*(ax i:ℝ)-c.1)^2+(p.2+2*(ay j:ℝ)-c.2)^2) ≤ R^2 := by
      simp only [ax,ay,Int.cast_add,Int.cast_natCast]
      linarith only [hx,hy]
    obtain ⟨Q,hQ,hpt⟩ := internal_square S c R hs p hp (ax i) (ay j) hc hne
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨Q,hQ,hpt⟩)
  have ha : (A.biUnion id).card ≤ A.card * 4 := by
    apply card_biUnion_le.trans
    calc
      ∑ Q ∈ A, (id Q).card ≤ ∑ _Q ∈ A, 4 :=
        sum_le_sum fun _ hQ => square_card_le (mem_filter.mp hQ).2.1
      _ = _ := by simp
  rw [card_product,card_range,← pow_two] at hcard
  have := hcard.trans (card_insert_le _ _)
  change 12*m ≤ A.card
  omega

/-- Suppose restoring any one of the lost points instead of a new one
cannot improve the score. Then each new point completes many squares
on the common part, giving a candidate list computed from the disk alone. -/
lemma common_completions (S T : Finset (ℝ × ℝ)) (hg : IsCircleGrid S)
    (hcard : S.card = T.card) (hm : 65536*(T \ S).card ≤ S.card)
    (hopt : ∀ x ∈ T \ S, ∀ y ∈ S \ T, numSquares (insert y (T.erase x)) ≤ numSquares T)
    (x : ℝ × ℝ) (hx : x ∈ T \ S) :
    6*(T \ S).card ≤
      ((insert x (S ∩ T)).powerset.filter fun Q => IsSquare Q ∧ x ∈ Q).card := by
  have he := card_sdiff_comm hcard
  obtain ⟨y,hy⟩ := (card_pos (s := S \ T)).mp (by
    rw [he]; exact card_pos.mpr ⟨x,hx⟩)
  have hxp := mem_sdiff.mp hx
  have hyp := mem_sdiff.mp hy
  have h1 := disk_degree S hg y hyp.1 _ hm
  have h2 := thinning S (S ∩ T) y
  rw [sdiff_inter_self_left,he] at h2
  have h3 := thinning T (S ∩ T) x
  rw [sdiff_inter_self_right] at h3
  have sub : S ∩ T ⊆ T.erase x := by
    refine subset_erase.mpr ⟨inter_subset_right,fun h => hxp.2 (mem_inter.mp h).1⟩
  have h4 : ((insert y (S ∩ T)).powerset.filter fun Q => IsSquare Q ∧ y ∈ Q).card ≤
      ((insert y (T.erase x)).powerset.filter fun Q => IsSquare Q ∧ y ∈ Q).card :=
    card_le_card (filter_subset_filter _ (powerset_mono.mpr (insert_subset_insert y sub)))
  have h5 := hopt x hx y hy
  have hne : y ∉ T.erase x := fun h => hyp.2 (mem_erase.mp h).2
  rw [erase_score (insert y (T.erase x)) y,erase_insert hne,erase_score T x] at h5
  omega

/-- Among the configurations beating every disk, take one closest to
the specified disk S. Every reverse exchange is then bounded by a disk. -/
lemma nearest_win (S U : Finset (ℝ × ℝ)) (hg : IsCircleGrid S)
    (hcard : S.card = U.card)
    (hwin : ∀ D : Finset (ℝ × ℝ), D.card = S.card → IsCircleGrid D → numSquares D < numSquares U) :
    ∃ T : Finset (ℝ × ℝ), T.card = S.card ∧ 0 < (T \ S).card ∧
      (T \ S).card ≤ (U \ S).card ∧
      (∀ D : Finset (ℝ × ℝ), D.card = S.card → IsCircleGrid D → numSquares D < numSquares T) ∧
      ∀ x ∈ T \ S, ∀ y ∈ S \ T, ∃ D : Finset (ℝ × ℝ), D.card = S.card ∧
        IsCircleGrid D ∧ numSquares (insert y (T.erase x)) ≤ numSquares D := by
  let P (k : ℕ) : Prop := ∃ T : Finset (ℝ × ℝ), T.card = S.card ∧ (T \ S).card = k ∧
    ∀ D : Finset (ℝ × ℝ), D.card = S.card → IsCircleGrid D → numSquares D < numSquares T
  have hex : ∃ k, P k := ⟨_,U,hcard.symm,rfl,hwin⟩
  obtain ⟨T,ht,he,hbest⟩ := Nat.find_spec hex
  have hp : 0 < (T \ S).card := by
    rw [card_pos,sdiff_nonempty]
    intro hsub
    have eq := eq_of_subset_of_card_le hsub ht.ge
    exact (ne_of_lt (hbest S rfl hg)) (congrArg numSquares eq.symm)
  refine ⟨T,ht,hp,he.le.trans (Nat.find_min' hex (m := (U \ S).card)
    ⟨U,hcard.symm,rfl,hwin⟩),hbest,?_⟩
  intro x hx y hy
  have hxp := mem_sdiff.mp hx
  have hyp := mem_sdiff.mp hy
  have hne : y ∉ T.erase x := fun h => hyp.2 (mem_erase.mp h).2
  have hsz : (insert y (T.erase x)).card = S.card := by
    rw [card_insert_of_notMem hne,card_erase_of_mem hxp.1]
    have hpos : 0 < T.card := card_pos.mpr ⟨x,hxp.1⟩
    omega
  have heq : insert y (T.erase x) \ S = (T \ S).erase x := by
    rw [← erase_sdiff_comm]
    ext z
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨rfl|hz,hout⟩
      · exact (hout hyp.1).elim
      · exact ⟨hz,hout⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  by_contra! hn
  have hle := Nat.find_min' hex (m := (T \ S).card-1)
    ⟨insert y (T.erase x),hsz,by rw [heq,card_erase_of_mem hx],hn⟩
  omega

-- Credit: @LordMike and @Dugongue for the following separation lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f78f3ce95894deeca9218b76cf0b62289111c971/proofs/Erdos757.erdos_757.variants.lowerBound.lean#L1952-L1989 (via LTS Wiki)
lemma exists_dual_ne_zero_on {V : Type*} [AddCommGroup V] [Module ℚ V] (s : Finset V)
    (hs : ∀ x ∈ s, x ≠ 0) : ∃ f : Dual ℚ V, ∀ x ∈ s, f x ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one ℚ ha0
    let bad : Finset ℚ :=
      insert (-(f a)) ((s.filter fun x => g x ≠ 0).image fun x => -(f x) / g x)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : ℚ) bad)
    have hcbad : c ∉ bad := fun h => hc (by simp [h])
    refine ⟨f + c • g, ?_⟩
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxa | hx
    · subst hxa
      rw [LinearMap.add_apply, LinearMap.smul_apply, hg, smul_eq_mul, mul_one]
      intro hzero
      apply hcbad
      have hcneg : c = -(f x) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hzero
      rw [hcneg]
      exact Finset.mem_insert_self _ _
    · rw [LinearMap.add_apply, LinearMap.smul_apply]
      by_cases hgx : g x = 0
      · simpa [hgx] using hf x hx
      · intro hsum
        apply hcbad
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hgx⟩, ?_⟩)
        have hsum' : c * g x = -(f x) := by
          rw [← sub_eq_zero]
          linear_combination hsum
        exact (eq_div_of_mul_eq hgx hsum').symm

/-- An additive map separating finitely many coordinates with integer
values there. No ordering or bound on the image is needed. -/
lemma integer_additive (A : Finset ℝ) :
    ∃ f : ℝ →+ ℝ, Set.InjOn f (A : Set ℝ) ∧ ∀ x ∈ A, ∃ z : ℤ, f x = (z:ℝ) := by
  let D := ((A ×ˢ A).image fun p => p.1 - p.2).erase 0
  obtain ⟨g,hg⟩ := exists_dual_ne_zero_on D (fun _ h => (mem_erase.mp h).1)
  let n := ∏ x ∈ A, (g x).den
  have hn : 0 < n := prod_pos fun x _ => (g x).den_pos
  let f : ℝ →+ ℝ :=
    { toFun := fun x => (((n:ℚ) * g x : ℚ):ℝ)
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add] }
  refine ⟨f,?_,?_⟩
  · intro x hx y hy he
    have h : (n:ℚ)*g x = (n:ℚ)*g y := Rat.cast_injective (α := ℝ) he
    have e := mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity) h
    by_contra hne
    have hd : x-y ∈ D := mem_erase.mpr ⟨sub_ne_zero.mpr hne,
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
    exact hg _ hd (by rw [map_sub,e,sub_self])
  · intro x hx
    obtain ⟨k,hk⟩ := (dvd_prod_of_mem (fun t => (g t).den) hx)
    have eq : (n:ℚ) * g x = (k:ℚ) * (g x).num := by
      have e : n = (g x).den*k := hk
      rw [e,Nat.cast_mul,mul_comm _ (k:ℚ),mul_assoc,Rat.den_mul_eq_num]
    refine ⟨(k:ℤ)*(g x).num,?_⟩
    change (((n:ℚ) * g x : ℚ):ℝ) = _
    rw [eq]
    push_cast
    rfl

/-- The same additive map on both coordinates preserves quarter-turns.
Injectivity on the vertices, not on all of the plane, prevents collapse. -/
lemma square_additive (f : ℝ →+ ℝ) (Q : Finset (ℝ × ℝ))
    (h : IsSquare Q)
    (hinj : Set.InjOn (fun p : ℝ × ℝ => (f p.1, f p.2)) (Q : Set (ℝ × ℝ))) :
    IsSquare (Q.image fun p => (f p.1,f p.2)) := by
  obtain ⟨⟨x,y⟩,⟨a,b⟩,hne,rfl⟩ := h
  refine ⟨(f x,f y),(f a,f b),?_,?_⟩
  · intro hz
    obtain ⟨ha,hb⟩ := Prod.mk.inj hz
    have e : (x+a,y+b) = (x-a,y-b) :=
      hinj (by simp) (by simp) (by simp [ha,hb])
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact hne (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
  · simp only [image_insert,image_singleton,map_add,map_sub]

/-- A planar competitor can be compared using only lattice competitors.
The argument works over arbitrary finite sets of real coordinates. -/
lemma to_lattice (P : Finset (ℝ × ℝ)) :
    ∃ U : Finset (ℝ × ℝ), U.card = P.card ∧
      (∀ p ∈ U, ∃ i j : ℤ, p = ((i:ℝ),(j:ℝ))) ∧ numSquares P ≤ numSquares U := by
  let A := P.image Prod.fst ∪ P.image Prod.snd
  obtain ⟨f,hf,hz⟩ := integer_additive A
  let F (p : ℝ × ℝ) := (f p.1,f p.2)
  have hc (p) (hp : p ∈ P) : p.1 ∈ A ∧ p.2 ∈ A :=
    ⟨mem_union_left _ (mem_image_of_mem _ hp),mem_union_right _ (mem_image_of_mem _ hp)⟩
  have hinj : Set.InjOn F (P : Set (ℝ × ℝ)) := by
    intro p hp q hq h
    exact Prod.ext (hf (hc p hp).1 (hc q hq).1 (congrArg Prod.fst h))
      (hf (hc p hp).2 (hc q hq).2 (congrArg Prod.snd h))
  refine ⟨P.image F,card_image_iff.mpr hinj,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi⟩ := hz _ (hc p hp).1
    obtain ⟨j,hj⟩ := hz _ (hc p hp).2
    exact ⟨i,j,Prod.ext hi hj⟩
  · unfold numSquares
    refine card_le_card_of_injOn (Finset.image F) ?_ ?_
    · intro Q hQ
      obtain ⟨hs,h⟩ := mem_filter.mp hQ
      have hsub := mem_powerset.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (image_mono F hsub),
        square_additive f Q h (hinj.mono (coe_subset.mpr hsub))⟩
    · intro Q hQ D hD he
      have h₁ := mem_powerset.mp (mem_filter.mp hQ).1
      have h₂ := mem_powerset.mp (mem_filter.mp hD).1
      apply Finset.coe_injective
      apply (hinj.image_eq_image_iff (coe_subset.mpr h₁) (coe_subset.mpr h₂)).mp
      rw [← coe_image,← coe_image,he]

lemma from_three (S : Finset (ℝ × ℝ)) (x : ℝ × ℝ)
    (h : 0 < ((insert x S).powerset.filter fun Q => IsSquare Q ∧ x ∈ Q).card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x = a + b - c := by
  obtain ⟨Q,hQ⟩ := card_pos.mp h
  obtain ⟨hsub,hs,hx⟩ := mem_filter.mp hQ
  obtain ⟨a,b,eq⟩ := corner hs hx
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    have hsingle : Q = {x} := by simp [eq,h0.1,h0.2]
    obtain ⟨⟨u,v⟩,⟨s,t⟩,hn,e⟩ := hs
    have h₁ : (u+s,v+t) ∈ Q := by simp [e]
    have h₂ : (u-s,v-t) ∈ Q := by simp [e]
    rw [hsingle,mem_singleton] at h₁ h₂
    obtain ⟨hu,hv⟩ := Prod.mk.inj (h₁.trans h₂.symm)
    exact hn (Prod.ext (by dsimp; linarith) (by dsimp; linarith))
  have lift (p : ℝ × ℝ) (hp : p ∈ Q) (he : p ≠ x) : p ∈ S :=
    (mem_insert.mp (mem_powerset.mp hsub hp)).resolve_left he
  refine ⟨(x.1+a,x.2+b),lift _ (by simp [eq]) ?_,(x.1-b,x.2+a),lift _ (by simp [eq]) ?_,
    (x.1+a-b,x.2+b+a),lift _ (by simp [eq]) ?_,?_⟩
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    rcases hne with h|h <;> apply h <;> linarith
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    rcases hne with h|h <;> apply h <;> linarith
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    rcases hne with h|h <;> apply h <;> linarith
  · apply Prod.ext <;> dsimp <;> ring

lemma sparse_union (P Q R A : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] [DecidablePred A]
    (hp : Filter.Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ) / N) Filter.atTop (nhds 0))
    (hq : Filter.Tendsto (fun N : ℕ => (((range N).filter Q).card : ℝ) / N) Filter.atTop (nhds 0))
    (hr : Filter.Tendsto (fun N : ℕ => (((range N).filter R).card : ℝ) / N) Filter.atTop (nhds 0))
    (h : ∀ n, A n → P n ∨ Q n ∨ R n) :
    Filter.Tendsto (fun N : ℕ => (((range N).filter A).card : ℝ) / N) Filter.atTop (nhds 0) := by
  have hu := hp.add (hq.add hr)
  rw [add_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  intro N
  let B (f : ℕ → Prop) [DecidablePred f] := (range N).filter f
  have hs : B A ⊆ B P ∪ (B Q ∪ B R) := by
    intro n hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    rcases h n ha with hx|hx|hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hx⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hn,hx⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hn,hx⟩))
  have hl : (B A).card ≤ (B P).card + ((B Q).card+(B R).card) :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  dsimp only
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hl

lemma sparse_sub (P A : ℕ → Prop)
    [DecidablePred P] [DecidablePred A]
    (hp : Filter.Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ) / N) Filter.atTop (nhds 0))
    (h : ∀ n, A n → P n) :
    Filter.Tendsto (fun N : ℕ => (((range N).filter A).card : ℝ) / N) Filter.atTop (nhds 0) := by
  exact sparse_union P P P A hp hp hp fun n hn => Or.inl (h n hn)

/-- The three sparse-set assertions are necessary as well. -/
theorem necessary (h : Filter.Tendsto
    (fun N : ℕ => (((range N).filter fun n => ¬ HasCircleGridMax n).card : ℝ) / N)
    Filter.atTop (nhds 0)) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · unfold H1
    refine sparse_sub _ _ h ?_
    intro n hn hex
    obtain ⟨S,hs,hg,hmax⟩ := hex
    refine hn ⟨S,S,hs,hg,hs,?_,by simp,fun U hu _ => hmax U hu⟩
    obtain ⟨c,r,hc⟩ := hg
    intro p hp
    obtain ⟨i,j,he,-⟩ := (hc p).mp hp
    exact ⟨i,j,he⟩
  · unfold H2
    refine sparse_sub _ _ h ?_
    rintro n ⟨_,T,-,-,ht,-,-,hwin⟩ ⟨D,hd,hg,hmax⟩
    exact (hwin D hd hg).not_ge (hmax T ht)
  · unfold H3
    refine sparse_sub _ _ h ?_
    rintro n ⟨_,T,-,-,ht,-,-,-,-,-,hwin⟩ ⟨D,hd,hg,hmax⟩
    exact (hwin D hd hg).not_ge (hmax T ht)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a051602.main := by
  intro h₁ h₂ h₃
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  refine sparse_union _ _ _ _ h₁ h₂ h₃ ?_
  intro n hbad
  apply or_iff_not_imp_left.mpr
  intro hgood
  obtain ⟨S,U,hs,hg,hu,-,hclose,hmax⟩ := not_not.mp hgood
  subst n
  have hbeats (D : Finset (ℝ × ℝ)) (hd : D.card = S.card) (hdg : IsCircleGrid D) :
      numSquares D < numSquares U := by
    by_contra! hle
    apply hbad
    refine ⟨D,hd,hdg,?_⟩
    intro P hp
    obtain ⟨V,hv,hint,hl⟩ := to_lattice P
    exact hl.trans ((hmax V (hv.trans hp) hint).trans hle)
  obtain ⟨T,ht,hpos,hsize,hwin,hback⟩ := nearest_win S U hg hu.symm hbeats
  have hsmall := (Nat.mul_le_mul_left 65536 hsize).trans hclose
  have hopt : ∀ x ∈ T \ S, ∀ y ∈ S \ T,
      numSquares (insert y (T.erase x)) ≤ numSquares T := by
    intro x hx y hy
    obtain ⟨D,hd,hdg,hb⟩ := hback x hx y hy
    exact hb.trans (hwin D hd hdg).le
  have hmany := common_completions S T hg ht.symm hsmall hopt
  have hloc : ∀ x ∈ T \ S, ∃ a ∈ S ∩ T, ∃ b ∈ S ∩ T, ∃ c ∈ S ∩ T, x = a + b - c :=
    fun x hx => from_three _ _ (lt_of_lt_of_le (by omega) (hmany x hx))
  by_cases h : (T \ S).card = 1
  · exact Or.inl ⟨S,T,rfl,hg,ht,h,hloc,hwin⟩
  · exact Or.inr ⟨S,T,rfl,hg,ht,by omega,hsmall,hloc,hmany,hback,hwin⟩

end OMA.R_oeis_a051602_R2
